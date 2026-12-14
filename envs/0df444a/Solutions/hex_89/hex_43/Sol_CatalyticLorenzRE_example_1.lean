-- Prove2me | solution 1 for CatalyticLorenzRE.example_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T05:01:37.241867+00:00
-- url     : https://prove2.me/submissions/b330d79b-21c5-4b0f-bbad-19e78d43463f

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E1
section S1


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def blk (F : Fin n → Matrix ι ι ℂ) : Matrix (ι × Fin n) (ι × Fin n) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then F a.2 a.1 b.1 else 0

lemma blk_mul (F G : Fin n → Matrix ι ι ℂ) : blk F * blk G = blk (fun x => F x * G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, mul_apply, of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

lemma blk_sub (F G : Fin n → Matrix ι ι ℂ) : blk F - blk G = blk (fun x => F x - G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

lemma blk_star (F : Fin n → Matrix ι ι ℂ) : (blk F)ᴴ = blk (fun x => (F x)ᴴ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, conjTranspose_apply, of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

lemma blk_zero : blk (fun _ : Fin n => (0 : Matrix ι ι ℂ)) = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩; simp [blk]

lemma blk_trace (F : Fin n → Matrix ι ι ℂ) : (blk F).trace = ∑ x, (F x).trace := by
  simp only [trace, diag, blk, of_apply, Fintype.sum_prod_type]
  simp
  exact Finset.sum_comm

lemma blk_nonneg (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, 0 ≤ F x) : 0 ≤ blk F := by
  have : ∀ x, ∃ B : Matrix ι ι ℂ, F x = star B * B := fun x =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h x)
  choose B hB using this
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨blk B, ?_⟩
  rw [star_eq_conjTranspose, blk_star, blk_mul]
  congr 1
  funext x
  rw [hB x]; rfl

lemma blk_smul (c : ℂ) (F : Fin n → Matrix ι ι ℂ) : c • blk F = blk (fun x => c • F x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.smul_apply, of_apply]
  split_ifs <;> simp

lemma blk_posPart (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, IsSelfAdjoint (F x)) :
    (blk F)⁺ = blk (fun x => (F x)⁺) := by
  have h1 := CFC.posPart_negPart_unique (a := blk F) (b := blk (fun x => (F x)⁺))
    (c := blk (fun x => (F x)⁻)) ?_ ?_ (blk_nonneg _ (fun x => CFC.posPart_nonneg _))
    (blk_nonneg _ (fun x => CFC.negPart_nonneg _))
  · exact h1.1
  · rw [blk_sub]
    congr 1
    funext x
    exact (CFC.posPart_sub_negPart (F x) (h x)).symm
  · rw [blk_mul]
    simp only [CFC.posPart_mul_negPart]
    exact blk_zero

lemma posPart_cfc (M : Matrix ι ι ℂ) : cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl


lemma sa_of (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (a b : ℝ) :
    IsSelfAdjoint (a • ρ - b • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact (IsSelfAdjoint.smul (star_trivial a) h1).sub (IsSelfAdjoint.smul (star_trivial b) h2)

lemma hockey_eq (A : Pair) (γ : ℝ) :
    A.hockey γ = ((A.ρ - (γ : ℂ) • A.σ)⁺).trace.re := by
  unfold Pair.hockey
  rw [posPart_cfc]

lemma trace_re_smul (r : ℝ) (N : Matrix ι ι ℂ) : (r • N).trace.re = r * N.trace.re := by
  rw [trace_smul]; simp

lemma tensor_hockey (A : Pair) (hA : A.IsState) (X : CPair) (hp : ∀ i, 0 ≤ X.p i)
    (hq : ∀ i, 0 ≤ X.q i) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ =
      ∑ x, if 0 < X.p x then X.p x * A.hockey (γ * X.q x / X.p x) else 0 := by
  have hρ : A.ρ.PosSemidef := hA.1.1
  have hσ : A.σ.PosSemidef := hA.2.1
  set F : Fin X.n → Matrix A.ι A.ι ℂ := fun x => X.p x • A.ρ - (γ * X.q x) • A.σ with hF
  have hM : kroneckerMap (· * ·) A.ρ (diagonal fun i => (X.p i : ℂ)) -
      (γ : ℂ) • kroneckerMap (· * ·) A.σ (diagonal fun i => (X.q i : ℂ)) = blk F := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [blk, hF, Matrix.sub_apply, Matrix.smul_apply,
      kroneckerMap_apply, of_apply, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.real_smul]; ring
    · simp [hxy]
  have h0 : (A.tensor X.toPair).hockey γ = ((blk F)⁺).trace.re := by
    rw [hockey_eq]
    exact congrArg (fun M => (M⁺).trace.re) hM
  rw [h0, blk_posPart F (fun x => sa_of _ _ hρ hσ _ _), blk_trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with hpx
  · have : F x = X.p x • (A.ρ - ((γ * X.q x / X.p x : ℝ) : ℂ) • A.σ) := by
      simp only [hF]
      rw [smul_sub, Complex.coe_smul, smul_smul]
      congr 2
      field_simp
    rw [this, CFC.posPart_smul_of_nonneg (hp x), trace_re_smul, hockey_eq]
  · have hp0 : X.p x = 0 := le_antisymm (not_lt.1 hpx) (hp x)
    have hle : F x ≤ 0 := by
      simp only [hF, hp0, zero_smul, zero_sub, neg_nonpos]
      exact smul_nonneg (mul_nonneg hγ (hq x)) hσ.nonneg
    have := (CFC.posPart_eq_zero_iff (F x) (sa_of _ _ hρ hσ _ _)).2 hle
    rw [this]; simp


end S1


structure Adm (h : ℝ → ℝ) (R : ℝ) : Prop where
  hR : 0 < R
  h0 : h 0 = 1
  anti : AntitoneOn h (Set.Ici 0)
  conv : ConvexOn ℝ (Set.Ici 0) h
  lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → h a - h b ≤ b - a
  van : ∀ s : ℝ, R ≤ s → h s = 0
section S3


variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_re_nonneg (P Q : Matrix ι ι ℂ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ
  have h1 : (P * (star B * B)).trace = (B * P * Bᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : (B * P * Bᴴ).PosSemidef := (Matrix.nonneg_iff_posSemidef.1 hP).mul_mul_conjTranspose_same B
  rw [h1]
  exact (Complex.nonneg_iff.1 h2.trace_nonneg).1

/-- indicator projection -/
noncomputable def proj (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) N

lemma cont_fin (N : Matrix ι ι ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ N) :=
  (Matrix.finite_real_spectrum (A := N)).continuousOn f

lemma proj_nonneg (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : 0 ≤ proj N := by
  unfold proj
  apply cfc_nonneg
  intro x _
  split_ifs <;> norm_num

lemma proj_le_one (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N ≤ 1 := by
  unfold proj
  have := cfc_le_algebraMap (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) 1 N
    (fun x _ => by split_ifs <;> norm_num) (cont_fin N _)
  simpa using this

lemma proj_mul (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N * N = N⁺ := by
  unfold proj
  have hm := cfc_mul (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (id : ℝ → ℝ) N
    (cont_fin N _) (cont_fin N _)
  rw [cfc_id ℝ N] at hm
  rw [← hm, ← posPart_cfc]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x
  · simp [hx, hx.le]
  · simp [hx, le_of_not_gt hx]


end S3
section S4
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma var_le (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) (Λ : Matrix ι ι ℂ) (h0 : 0 ≤ Λ)
    (h1 : Λ ≤ 1) : (Λ * N).trace.re ≤ (N⁺).trace.re := by
  have e : N = N⁺ - N⁻ := (CFC.posPart_sub_negPart N hN).symm
  have a1 := tr_re_nonneg (1 - Λ) (N⁺) (sub_nonneg.2 h1) (CFC.posPart_nonneg N)
  have a2 := tr_re_nonneg Λ (N⁻) h0 (CFC.negPart_nonneg N)
  have : (Λ * N).trace = (Λ * N⁺).trace - (Λ * N⁻).trace := by
    conv_lhs => rw [e]
    rw [Matrix.mul_sub, trace_sub]
  rw [this, Complex.sub_re]
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re] at a1
  linarith

lemma var_eq (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) :
    ((proj N) * N).trace.re = (N⁺).trace.re := by
  rw [proj_mul N hN]

def IsEff (Λ : Matrix ι ι ℂ) : Prop := 0 ≤ Λ ∧ Λ ≤ 1

lemma saN (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (s : ℝ) :
    IsSelfAdjoint (ρ - (s : ℂ) • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact h1.sub (IsSelfAdjoint.smul (by unfold IsSelfAdjoint; rw [Complex.star_def]; exact Complex.conj_ofReal s) h2)

lemma lin (ρ σ Λ : Matrix ι ι ℂ) (s : ℝ) :
    (Λ * (ρ - (s : ℂ) • σ)).trace.re = (Λ * ρ).trace.re - s * (Λ * σ).trace.re := by
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

structure QOK (A : Pair) : Prop where
  rho : A.ρ.PosSemidef
  sig : A.σ.PosSemidef
  trr : A.ρ.trace = 1
  trs : A.σ.trace = 1

lemma hockey_ge (A : Pair) (hA : QOK A) (s : ℝ) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re ≤ A.hockey s := by
  rw [← lin, hockey_eq]
  exact var_le _ (saN _ _ hA.rho hA.sig s) Λ hΛ.1 hΛ.2

lemma hockey_ex (A : Pair) (hA : QOK A) (s : ℝ) :
    ∃ Λ : Matrix A.ι A.ι ℂ, IsEff Λ ∧
      (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re = A.hockey s := by
  refine ⟨proj (A.ρ - (s : ℂ) • A.σ), ⟨proj_nonneg _ (saN _ _ hA.rho hA.sig s),
    proj_le_one _ (saN _ _ hA.rho hA.sig s)⟩, ?_⟩
  rw [← lin, hockey_eq]
  exact var_eq _ (saN _ _ hA.rho hA.sig s)

lemma tr_le_one (A : Pair) (hA : QOK A) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    0 ≤ (Λ * A.σ).trace.re ∧ (Λ * A.σ).trace.re ≤ 1 := by
  refine ⟨tr_re_nonneg _ _ hΛ.1 (Matrix.nonneg_iff_posSemidef.2 hA.sig), ?_⟩
  have := tr_re_nonneg (1 - Λ) A.σ (sub_nonneg.2 hΛ.2) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re, hA.trs] at this
  simp at this
  linarith

lemma hockey_zero (A : Pair) (hA : QOK A) : A.hockey 0 = 1 := by
  rw [hockey_eq]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  rw [(CFC.posPart_eq_self A.ρ).2 (Matrix.nonneg_iff_posSemidef.2 hA.rho), hA.trr]
  simp

lemma hockey_van (A : Pair) (hA : QOK A) (R : ℝ) (hR : A.ρ ≤ (R : ℂ) • A.σ) (s : ℝ) (hs : R ≤ s) :
    A.hockey s = 0 := by
  rw [hockey_eq]
  have : (A.ρ - (s : ℂ) • A.σ)⁺ = 0 := by
    rw [CFC.posPart_eq_zero_iff _ (saN _ _ hA.rho hA.sig s)]
    have h1 : ((s : ℂ) - R) • A.σ ≥ 0 := by
      have : ((s : ℂ) - R) = ((s - R : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.coe_smul]
      exact smul_nonneg (by linarith) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
    have : A.ρ - (s : ℂ) • A.σ = (A.ρ - (R : ℂ) • A.σ) - ((s : ℂ) - R) • A.σ := by
      rw [sub_smul]; abel
    rw [this]
    have h2 : A.ρ - (R : ℂ) • A.σ ≤ 0 := sub_nonpos.2 hR
    exact sub_nonpos.2 (h2.trans h1)
  rw [this]; simp

lemma adm_hockey (A : Pair) (hA : QOK A) (R : ℝ) (hR0 : 0 < R) (hR : A.ρ ≤ (R : ℂ) • A.σ) :
    Adm A.hockey R := by
  refine ⟨hR0, hockey_zero A hA, ?_, ?_, ?_, fun s hs => hockey_van A hA R hR s hs⟩
  · intro x hx y hy hxy
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA y
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    have : 0 ≤ (y - x) * (Λ * A.σ).trace.re := mul_nonneg (by linarith) h2.1
    linarith
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA (a • x + b • y)
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := hockey_ge A hA y Λ hΛ
    simp only [smul_eq_mul] at hE ⊢
    have e : (Λ * A.ρ).trace.re - (a * x + b * y) * (Λ * A.σ).trace.re =
        a * ((Λ * A.ρ).trace.re - x * (Λ * A.σ).trace.re) +
        b * ((Λ * A.ρ).trace.re - y * (Λ * A.σ).trace.re) := by
      have : (Λ * A.ρ).trace.re = (a + b) * (Λ * A.ρ).trace.re := by rw [hab, one_mul]
      nlinarith [this]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro a b ha hab
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA a
    have h1 := hockey_ge A hA b Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2.2)]

lemma proj_idem (N : Matrix ι ι ℂ) : proj N * proj N = proj N := by
  unfold proj
  rw [← cfc_mul _ _ N (cont_fin N _) (cont_fin N _)]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x <;> simp [hx]

lemma proj_sa (N : Matrix ι ι ℂ) : IsSelfAdjoint (proj N) := cfc_predicate _ _

lemma le_trace (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) : ρ ≤ (ρ.trace.re) • (1 : Matrix ι ι ℂ) := by
  have hH := hρ.isHermitian
  have h1 := cfc_le_algebraMap (fun x : ℝ => x) (ρ.trace.re) ρ ?_ (cont_fin ρ _)
  · rw [cfc_id' ℝ ρ] at h1
    simpa [Algebra.algebraMap_eq_smul_one] using h1
  · intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum, RCLike.ofReal_re]
    exact Finset.single_le_sum (f := fun j => hH.eigenvalues j)
      (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma proj_le_smul (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ proj σ ≤ r • σ := by
  have hH := hσ.isHermitian
  refine ⟨∑ i, (hH.eigenvalues i)⁻¹, Finset.sum_nonneg (fun i _ => inv_nonneg.2 (hσ.eigenvalues_nonneg i)), ?_⟩
  set r := ∑ i, (hH.eigenvalues i)⁻¹ with hr
  have h0 : 0 ≤ cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ := by
    apply cfc_nonneg
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := hσ.eigenvalues_nonneg i
    by_cases hp : 0 < hH.eigenvalues i
    · have : (hH.eigenvalues i)⁻¹ ≤ r :=
        Finset.single_le_sum (f := fun j => (hH.eigenvalues j)⁻¹)
          (fun j _ => inv_nonneg.2 (hσ.eigenvalues_nonneg j)) (Finset.mem_univ i)
      rw [inv_le_iff_one_le_mul₀ hp] at this
      simp only [hp, if_true]; linarith
    · have : hH.eigenvalues i = 0 := le_antisymm (not_lt.1 hp) hi
      simp [this]
  have e : cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ = r • σ - proj σ := by
    unfold proj
    rw [cfc_sub _ _ σ (cont_fin σ _) (cont_fin σ _), cfc_const_mul r (fun x => x) σ (cont_fin σ _),
      cfc_id' ℝ σ]
  rw [e] at h0
  exact sub_nonneg.1 h0

lemma supp_bound (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : SuppLE ρ σ) : ∃ R : ℝ, 0 < R ∧ ρ ≤ (R : ℂ) • σ := by
  have hσs : IsSelfAdjoint σ := hσ.isHermitian
  have hσn : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.2 hσ
  have hPσ : proj σ * σ = σ := by rw [proj_mul σ hσs]; exact (CFC.posPart_eq_self σ).2 hσn
  have hPρ : proj σ * ρ = ρ := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨w, hw⟩ := hs ⟨v, rfl⟩
    have hw' : σ *ᵥ w = ρ *ᵥ v := hw
    rw [← hw', Matrix.mulVec_mulVec, hPσ]
  have hPh : (proj σ)ᴴ = proj σ := by
    have := (proj_sa σ).star_eq
    rwa [star_eq_conjTranspose] at this
  have hρP : ρ * proj σ = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hPh, hρ.isHermitian.eq] at this
  have hρPP : proj σ * ρ * (proj σ)ᴴ = ρ := by rw [hPh, hPρ, hρP]
  obtain ⟨r, hr0, hr⟩ := proj_le_smul σ hσ
  set c := ρ.trace.re with hc
  have hc0 : 0 ≤ c := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
  have h1 : 0 ≤ c • (1 : Matrix ι ι ℂ) - ρ := sub_nonneg.2 (le_trace ρ hρ)
  have h2 := (Matrix.nonneg_iff_posSemidef.1 h1).mul_mul_conjTranspose_same (proj σ)
  rw [Matrix.mul_sub, Matrix.sub_mul, hρPP, hPh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    proj_idem] at h2
  have h3 : ρ ≤ c • proj σ := sub_nonneg.1 (Matrix.nonneg_iff_posSemidef.2 h2)
  have h4 : c • proj σ ≤ c • (r • σ) := smul_le_smul_of_nonneg_left hr hc0
  have h5 : c • (r • σ) ≤ (c * r + 1) • σ := by
    rw [smul_smul]
    have : 0 ≤ (c * r + 1) • σ - (c * r) • σ := by
      rw [← sub_smul]; simpa using hσn
    exact sub_nonneg.1 this
  refine ⟨c * r + 1, by positivity, ?_⟩
  rw [Complex.coe_smul]
  exact h3.trans (h4.trans h5)
end S4
section S5

lemma posPart_cfc' {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

lemma diag_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (h : ∀ i, 0 ≤ d i) :
    (0 : Matrix ι ι ℂ) ≤ diagonal (fun i => (d i : ℂ)) := by
  have : (diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.nonneg_iff]; simp [h i]
  exact this.nonneg

lemma diag_posPart {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (diagonal (fun i => (d i : ℂ)))⁺ = diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) := by
  have h1 := CFC.posPart_negPart_unique (a := diagonal (fun i => (d i : ℂ)))
    (b := diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)))
    (c := diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ))) ?_ ?_
    (diag_nonneg _ (fun i => le_max_right _ _)) (diag_nonneg _ (fun i => le_max_right _ _))
  · exact h1.1
  · ext i j
    simp only [Matrix.sub_apply, diagonal_apply]
    split_ifs with hij
    · rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; push_cast; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; push_cast; ring
    · simp
  · have : (fun i => ((max (d i) 0 : ℝ) : ℂ) * ((max (-d i) 0 : ℝ) : ℂ)) = fun _ => 0 := by
      funext i
      rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_right (by linarith : -d i ≤ 0)]; simp
    rw [diagonal_mul_diagonal, this]; exact diagonal_zero

lemma hockey_diag_gen (n : ℕ) (p q : Fin n → ℝ) (γ : ℝ) :
    (cfc (fun x : ℝ => max x 0)
      ((diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)))).trace.re = ∑ i, max (p i - γ * q i) 0 := by
  rw [posPart_cfc']
  have this : (diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)) = diagonal (fun i => ((p i - γ * q i : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply]
    split_ifs with h
    · simp
    · simp
  rw [this, diag_posPart, trace_diagonal, Complex.re_sum]
  simp

lemma hockey_toPair (X : CPair) (γ : ℝ) : X.toPair.hockey γ = X.curve γ :=
  hockey_diag_gen X.n X.p X.q γ
end S5
section SA
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_one_sub (A : Pair) (hA : QOK A) (Λ : Matrix A.ι A.ι ℂ) :
    ((1 - Λ) * A.σ).trace.re = 1 - (Λ * A.σ).trace.re := by
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re, hA.trs]; simp

lemma isEffect_iff (Λ : Matrix ι ι ℂ) : Pair.IsEffect Λ ↔ IsEff Λ := by
  unfold Pair.IsEffect IsEff
  rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]

lemma pg_val (A : Pair) (hA : QOK A) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    A.pguess t = (1 - t) + t * A.hockey ((1 - t) / t) := by
  unfold Pair.pguess
  apply IsGreatest.csSup_eq
  constructor
  · by_cases ht0 : t = 0
    · subst ht0
      refine ⟨0, ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩, ?_⟩
      simp [hA.trs]
    · obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA ((1 - t) / t)
      refine ⟨Λ, (isEffect_iff Λ).2 hΛ, ?_⟩
      rw [tr_one_sub A hA, ← hE]
      field_simp
      ring
  · rintro v ⟨Λ, hΛ, rfl⟩
    have hΛ' := (isEffect_iff Λ).1 hΛ
    rw [tr_one_sub A hA]
    by_cases ht0 : t = 0
    · subst ht0
      have := (tr_le_one A hA Λ hΛ').1
      simp [hockey_zero]
      linarith
    · have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1 := hockey_ge A hA ((1 - t) / t) Λ hΛ'
      have h2 := mul_le_mul_of_nonneg_left h1 ht'.le
      have : t * ((Λ * A.ρ).trace.re - (1 - t) / t * (Λ * A.σ).trace.re) =
          t * (Λ * A.ρ).trace.re - (1 - t) * (Λ * A.σ).trace.re := by
        field_simp
      linarith

lemma lorenz_hockey (A B : Pair) (hA : QOK A) (hB : QOK B) (h : LorenzGE A B) (γ : ℝ)
    (hγ : 0 ≤ γ) : B.hockey γ ≤ A.hockey γ := by
  have ht : (0 : ℝ) < 1 / (1 + γ) := by positivity
  have ht1 : 1 / (1 + γ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have := h (1 / (1 + γ)) ⟨ht.le, ht1⟩
  rw [pg_val A hA _ ⟨ht.le, ht1⟩, pg_val B hB _ ⟨ht.le, ht1⟩] at this
  have e : (1 - 1 / (1 + γ)) / (1 / (1 + γ)) = γ := by
    field_simp; ring
  rw [e] at this
  have := le_of_mul_le_mul_left (by linarith : 1 / (1 + γ) * B.hockey γ ≤ 1 / (1 + γ) * A.hockey γ) ht
  exact this

lemma hockey_lorenz (A B : Pair) (hA : QOK A) (hB : QOK B)
    (h : ∀ γ : ℝ, 0 ≤ γ → B.hockey γ ≤ A.hockey γ) : LorenzGE A B := by
  intro t ht
  rw [pg_val A hA t ht, pg_val B hB t ht]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have : 0 ≤ (1 - t) / t := div_nonneg (by linarith [ht.2]) ht'.le
    have := mul_le_mul_of_nonneg_left (h _ this) ht'.le
    linarith

end SA
section SB

noncomputable def uu (x : ℝ) : ℝ := (x - 1) ^ 2 + 1 / 16
noncomputable def w0 (x : ℝ) : ℝ := (1 / 16) / (uu x * Real.sqrt (uu x))
noncomputable def gg (x : ℝ) : ℝ := (x - 1) / Real.sqrt (uu x)

lemma uu_pos (x : ℝ) : 0 < uu x := by unfold uu; positivity
lemma sqrt_uu_pos (x : ℝ) : 0 < Real.sqrt (uu x) := Real.sqrt_pos.2 (uu_pos x)
lemma sq_sqrt_uu (x : ℝ) : Real.sqrt (uu x) ^ 2 = uu x := Real.sq_sqrt (uu_pos x).le

lemma w0_pos (x : ℝ) : 0 < w0 x := by
  unfold w0; have := uu_pos x; have := sqrt_uu_pos x; positivity

lemma hasDeriv_uu (x : ℝ) : HasDerivAt uu (2 * (x - 1)) x := by
  unfold uu
  have := ((hasDerivAt_id x).sub_const 1).pow 2
  simpa using this.add_const (1 / 16)

lemma hasDeriv_f (x : ℝ) : HasDerivAt fEx (gg x) x := by
  have h := ((hasDeriv_uu x).sqrt (uu_pos x).ne').sub_const (1 / 4)
  have e : fEx = fun y => Real.sqrt (uu y) - 1 / 4 := by
    funext y; unfold fEx uu; rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold gg
  have := sqrt_uu_pos x
  field_simp

lemma hasDeriv_gg (x : ℝ) : HasDerivAt gg (w0 x) x := by
  have hs := (hasDeriv_uu x).sqrt (uu_pos x).ne'
  have h := ((hasDerivAt_id x).sub_const 1).div hs (sqrt_uu_pos x).ne'
  have e : gg = fun y => (id y - 1) / Real.sqrt (uu y) := by
    funext y; rfl
  rw [e]
  refine h.congr_deriv ?_
  unfold w0
  have h1 := sqrt_uu_pos x
  have h2 := sq_sqrt_uu x
  have h3 := uu_pos x
  set s := Real.sqrt (uu x)
  have hu : uu x = (x - 1) ^ 2 + 1 / 16 := rfl
  field_simp
  simp only [id]
  rw [← h2]
  have e2 : s ^ 2 - (x - 1) * (x - 1) = 1 / 16 := by nlinarith
  rw [e2]; ring

lemma d2_eq (x : ℝ) (hx : 0 < x) : d2 fEx x = w0 x := by
  unfold d2
  have h1 : derivWithin fEx (Set.Ici 0) =ᶠ[nhds x] gg := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : y ∈ Set.Ici (0:ℝ) := Set.mem_Ici.2 (le_of_lt hy)
    exact ((hasDeriv_f y).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 y hy')
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx), h1.deriv_eq]
  exact (hasDeriv_gg x).deriv

end SB
section SC
open Filter Topology

lemma gg_tendsto : Tendsto gg atTop (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ => (x - 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h2 : Tendsto (fun x : ℝ => 1 / Real.sqrt (1 + (1 / 16) * ((x - 1)⁻¹) ^ 2)) atTop
      (nhds (1 / Real.sqrt (1 + (1 / 16) * (0 : ℝ) ^ 2))) := by
    refine Tendsto.div tendsto_const_nhds ?_ (by simp)
    exact (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (h1.pow 2)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Real.sqrt_one, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx' : 0 < x - 1 := by linarith
  unfold gg uu
  have : (x - 1) ^ 2 + 1 / 16 = (x - 1) ^ 2 * (1 + 1 / 16 * ((x - 1)⁻¹) ^ 2) := by
    field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hx'.le]
  have : 0 < Real.sqrt (1 + 1 / 16 * ((x - 1)⁻¹) ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

lemma gg_zero : gg 0 = -(4 / Real.sqrt 17) := by
  unfold gg uu
  have : ((0:ℝ) - 1) ^ 2 + 1 / 16 = 17 / 16 := by norm_num
  rw [this, Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  norm_num

lemma w0_integrableOn : IntegrableOn w0 (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (g := gg) (l := 1) (hasDeriv_gg 0).continuousAt.continuousWithinAt
    (fun x _ => hasDeriv_gg x) (fun x _ => (w0_pos x).le) gg_tendsto

end SC
section SD
open Filter Topology

lemma w0_total : ∫ x in Set.Ioi (0:ℝ), w0 x = 1 + 4 / Real.sqrt 17 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hasDeriv_gg 0).continuousAt.continuousWithinAt
    (fun x _ => hasDeriv_gg x) (fun x _ => (w0_pos x).le) gg_tendsto, gg_zero]
  ring

lemma int_gen (F : ℝ → ℝ) (c : ℝ) (hF : ContinuousOn F (Set.Ici 0))
    (hb : ∀ γ : ℝ, 0 ≤ γ → |F γ| ≤ c) :
    IntegrableOn (fun γ => w0 γ * F γ) (Set.Ioi 0) := by
  have hw : Continuous w0 := by
    have hu : Continuous uu := by unfold uu; fun_prop
    unfold w0
    refine Continuous.div continuous_const (Continuous.mul hu (Real.continuous_sqrt.comp hu)) (fun x => ?_)
    have := uu_pos x; have := sqrt_uu_pos x; positivity
  have hm : AEStronglyMeasurable (fun γ => w0 γ * F γ) (volume.restrict (Set.Ioi 0)) :=
    (hw.continuousOn.mul (hF.mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' (w0_integrableOn.const_mul c) hm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun γ hγ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (w0_pos γ)]
  have := hb γ (le_of_lt hγ)
  nlinarith [w0_pos γ]

lemma trivCurve_cont : Continuous trivCurve := by
  unfold trivCurve; fun_prop

lemma hk_bounds (A : Pair) (hA : A.IsQ) :
    (∀ γ : ℝ, 0 ≤ γ → 0 ≤ A.hockey γ ∧ A.hockey γ ≤ 1) ∧ ContinuousOn A.hockey (Set.Ici 0) := by
  have hQ : QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  have H := adm_hockey A hQ R hR0 hR
  refine ⟨fun γ hγ => ⟨?_, ?_⟩, ?_⟩
  · by_cases hg : γ ≤ R
    · have := H.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 hR0.le) hg
      rw [H.van R le_rfl] at this; exact this
    · rw [H.van γ (le_of_not_ge hg)]
  · have := H.anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hγ) hγ
    rw [H.h0] at this; exact this
  · have : LipschitzOnWith 1 A.hockey (Set.Ici 0) := by
      refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
      have hx' : 0 ≤ x := hx
      have hy' : 0 ≤ y := hy
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      rcases le_total x y with h | h
      · have h1 := H.lip x y hx' h
        have h2 := H.anti (Set.mem_Ici.2 hx') (Set.mem_Ici.2 hy') h
        rw [abs_of_nonneg (by linarith : 0 ≤ A.hockey x - A.hockey y), abs_of_nonpos (by linarith)]
        linarith
      · have h1 := H.lip y x hy' h
        have h2 := H.anti (Set.mem_Ici.2 hy') (Set.mem_Ici.2 hx') h
        rw [abs_of_nonpos (by linarith : A.hockey x - A.hockey y ≤ 0), abs_of_nonneg (by linarith)]
        linarith
    exact this.continuousOn

lemma int_hk (A : Pair) (hA : A.IsQ) :
    IntegrableOn (fun γ => w0 γ * (A.hockey γ - trivCurve γ)) (Set.Ioi 0) := by
  obtain ⟨hb, hc⟩ := hk_bounds A hA
  refine int_gen _ 1 (hc.sub trivCurve_cont.continuousOn) (fun γ hγ => ?_)
  have := hb γ hγ
  have h1 : 0 ≤ trivCurve γ := le_max_right _ _
  have h2 : trivCurve γ ≤ 1 := max_le (by linarith) (by norm_num)
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma ht_eq (A : Pair) :
    htFdiv (d2 fEx) A = ∫ γ in Set.Ioi (0:ℝ), w0 γ * (A.hockey γ - trivCurve γ) := by
  unfold htFdiv
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [d2_eq x hx]

lemma qld : IsQLD (htFdiv (d2 fEx)) := by
  intro A B hA hB hL
  have hQA : QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  have hQB : QOK B := ⟨hB.1.1.1, hB.1.2.1, hB.1.1.2, hB.1.2.2⟩
  rw [ht_eq, ht_eq]
  refine setIntegral_mono_on (int_hk B hB) (int_hk A hA) measurableSet_Ioi (fun γ hγ => ?_)
  have := lorenz_hockey A B hQA hQB hL γ (le_of_lt hγ)
  have := w0_pos γ
  nlinarith

lemma lip (A B : Pair) (hA : A.IsQ) (hB : B.IsQ) :
    |htFdiv (d2 fEx) A - htFdiv (d2 fEx) B| ≤
      (1 + 4 / Real.sqrt 17) * supNorm (fun γ => A.hockey γ - B.hockey γ) := by
  obtain ⟨hbA, hcA⟩ := hk_bounds A hA
  obtain ⟨hbB, hcB⟩ := hk_bounds B hB
  have hbd : ∀ γ : ℝ, 0 ≤ γ → |A.hockey γ - B.hockey γ| ≤ 1 := by
    intro γ hγ
    have := hbA γ hγ; have := hbB γ hγ
    rw [abs_le]; constructor <;> linarith [(hbA γ hγ).1, (hbA γ hγ).2, (hbB γ hγ).1, (hbB γ hγ).2]
  set S := supNorm (fun γ => A.hockey γ - B.hockey γ) with hS
  have hSb : ∀ γ : ℝ, 0 ≤ γ → |A.hockey γ - B.hockey γ| ≤ S := by
    intro γ hγ
    have hbdd : BddAbove (Set.range fun γ : Set.Ici (0:ℝ) => |A.hockey γ - B.hockey γ|) :=
      ⟨1, by rintro _ ⟨⟨x, hx⟩, rfl⟩; exact hbd x hx⟩
    exact le_ciSup hbdd (⟨γ, hγ⟩ : Set.Ici (0:ℝ))
  rw [ht_eq, ht_eq, ← integral_sub (int_hk A hA) (int_hk B hB)]
  have e : ∀ γ : ℝ, w0 γ * (A.hockey γ - trivCurve γ) - w0 γ * (B.hockey γ - trivCurve γ) =
      w0 γ * (A.hockey γ - B.hockey γ) := fun γ => by ring
  simp only [e]
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi (0:ℝ)))
    (f := fun γ => w0 γ * (A.hockey γ - B.hockey γ)) (g := fun γ => S * w0 γ)
    (w0_integrableOn.const_mul S) ?_
  · rw [Real.norm_eq_abs, integral_const_mul] at this
    have h2 := w0_total
    calc _ ≤ S * ∫ γ in Set.Ioi (0:ℝ), w0 γ := this
      _ = _ := by rw [h2]; ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun γ hγ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (w0_pos γ)]
    have := hSb γ (le_of_lt hγ)
    nlinarith [w0_pos γ]

end SD
section SE
open Filter Topology

lemma w0_cont : Continuous w0 := by
  have hu : Continuous uu := by unfold uu; fun_prop
  unfold w0
  refine Continuous.div continuous_const (Continuous.mul hu (Real.continuous_sqrt.comp hu)) (fun x => ?_)
  have := uu_pos x; have := sqrt_uu_pos x; positivity

lemma fEx_one : fEx 1 = 0 := by
  unfold fEx
  have : Real.sqrt (((1:ℝ) - 1) ^ 2 + 1 / 16) = 1 / 4 := by
    rw [show ((1:ℝ) - 1) ^ 2 + 1 / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

lemma Jint (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun γ => w0 γ * max (c - γ) 0) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), w0 γ * max (c - γ) 0 = fEx c - fEx 0 - c * gg 0 := by
  have hI : IntegrableOn (fun γ => w0 γ * max (c - γ) 0) (Set.Ioi 0) := by
    refine int_gen (fun γ => max (c - γ) 0) c (by fun_prop) (fun γ hγ => ?_)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hc
  refine ⟨hI, ?_⟩
  have key : ∫ γ in Set.Ioi (0:ℝ), w0 γ * max (c - γ) 0 =
      ∫ γ in Set.Ioc (0:ℝ) c, w0 γ * max (c - γ) 0 := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      (Set.Ioc_subset_Ioi_self) ?_
    intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    have := hx.2 hx.1
    rw [max_eq_right (by linarith)]; simp
  rw [key, ← intervalIntegral.integral_of_le hc]
  have hd : ∀ x ∈ Set.uIcc 0 c, HasDerivAt (fun x => (c - x) * gg x + fEx x)
      (w0 x * max (c - x) 0) x := by
    intro x hx
    rw [Set.uIcc_of_le hc] at hx
    have h1 := ((hasDerivAt_id x).const_sub c).mul (hasDeriv_gg x)
    have h2 := h1.add (hasDeriv_f x)
    refine h2.congr_deriv ?_
    rw [max_eq_left (by linarith [hx.2])]
    simp; ring
  have hc2 : Continuous (fun x => w0 x * max (c - x) 0) := w0_cont.mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _)]
  simp only [sub_self, zero_mul, zero_add, sub_zero]
  ring

end SE
section SF
open Filter Topology

lemma toPair_IsQ (X : CPair) (hX : X.IsFin) : X.toPair.IsQ := by
  have hd : ∀ (r : Fin X.n → ℝ), (∀ i, 0 ≤ r i) → ∑ i, r i = 1 →
      IsDensity (diagonal (fun i => (r i : ℂ)) : Matrix (Fin X.n) (Fin X.n) ℂ) := by
    intro r h0 h1
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.nonneg_iff]; simp [h0 i]
    · rw [trace_diagonal]
      exact_mod_cast h1
  refine ⟨⟨hd _ hX.1.1 hX.1.2, hd _ hX.2.1.1 hX.2.1.2⟩, ?_⟩
  unfold SuppLE CPair.toPair
  rintro v ⟨w, rfl⟩
  refine ⟨fun i => if X.q i = 0 then 0 else (X.p i / X.q i) * w i, ?_⟩
  show (diagonal fun i => (X.q i : ℂ)) *ᵥ _ = (diagonal fun i => (X.p i : ℂ)) *ᵥ w
  funext i
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  by_cases hq : X.q i = 0
  · have hp := hX.2.2 i hq
    simp [hq, hp]
  · simp only [hq, if_false]
    push_cast
    field_simp [hq]

lemma lorenzCont : LorenzCont (restr (htFdiv (d2 fEx))) := by
  intro R _ ε hε
  have hC : 0 < 1 + 4 / Real.sqrt 17 := by positivity
  refine ⟨ε / (1 + 4 / Real.sqrt 17), by positivity, ?_⟩
  intro X Y hX hY hXY
  have fin : ∀ Z : CPair, Z.InLR R → Z.IsFin := by
    intro Z hZ
    refine ⟨hZ.1, hZ.2.1, fun i hi => ?_⟩
    have := hZ.2.2 i
    rw [hi] at this
    exact le_antisymm (by simpa using this) (hZ.1.1 i)
  have h := lip X.toPair Y.toPair (toPair_IsQ X (fin X hX)) (toPair_IsQ Y (fin Y hY))
  have hS : supNorm (fun γ => X.toPair.hockey γ - Y.toPair.hockey γ) ≤
      ε / (1 + 4 / Real.sqrt 17) := by
    have : Nonempty (Set.Ici (0:ℝ)) := ⟨⟨0, Set.mem_Ici.2 le_rfl⟩⟩
    refine ciSup_le (fun γ => ?_)
    beta_reduce
    rw [hockey_toPair, hockey_toPair]
    exact hXY γ γ.2
  unfold restr
  calc _ ≤ _ := h
    _ ≤ (1 + 4 / Real.sqrt 17) * (ε / (1 + 4 / Real.sqrt 17)) := mul_le_mul_of_nonneg_left hS hC.le
    _ = ε := by field_simp

end SF
section SG
open Filter Topology

lemma term (c d q : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IntegrableOn (fun γ => w0 γ * (q * (max (c - γ) 0 - max (d - γ) 0))) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), w0 γ * (q * (max (c - γ) 0 - max (d - γ) 0)) =
      q * ((fEx c - fEx 0 - c * gg 0) - (fEx d - fEx 0 - d * gg 0)) := by
  obtain ⟨h1, e1⟩ := Jint c hc
  obtain ⟨h2, e2⟩ := Jint d hd
  have e : (fun γ => w0 γ * (q * (max (c - γ) 0 - max (d - γ) 0))) =
      fun γ => q * (w0 γ * max (c - γ) 0) - q * (w0 γ * max (d - γ) 0) := by
    funext γ; ring
  rw [e]
  refine ⟨(h1.const_mul q).sub (h2.const_mul q), ?_⟩
  rw [integral_sub (h1.const_mul q) (h2.const_mul q), integral_const_mul, integral_const_mul, e1, e2]
  ring

lemma cl_eq (X : CPair) (hX : X.IsFin) : htFdiv (d2 fEx) X.toPair = fdivCl fEx X := by
  have hq0 : ∀ x, 0 ≤ X.q x := hX.2.1.1
  have hp0 : ∀ x, 0 ≤ X.p x := hX.1.1
  have hpq : ∀ x, ¬ 0 < X.q x → X.p x = 0 ∧ X.q x = 0 := by
    intro x hx
    have : X.q x = 0 := le_antisymm (not_lt.1 hx) (hq0 x)
    exact ⟨hX.2.2 x this, this⟩
  have step1 : ∀ γ : ℝ, 0 ≤ γ → X.toPair.hockey γ - trivCurve γ =
      ∑ x, (if 0 < X.q x then X.q x * (max (X.p x / X.q x - γ) 0 - max (1 - γ) 0) else 0) := by
    intro γ hγ
    rw [hockey_toPair]
    have h1 : trivCurve γ = ∑ x, (if 0 < X.q x then X.q x * max (1 - γ) 0 else 0) := by
      have : ∑ x, (if 0 < X.q x then X.q x * max (1 - γ) 0 else 0) = (∑ x, X.q x) * max (1 - γ) 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : 0 < X.q x
        · simp [hx]
        · simp [hx, (hpq x hx).2]
      rw [this, hX.2.1.2, one_mul]; rfl
    rw [h1, CPair.curve, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : 0 < X.q x
    · simp only [hx, if_true]
      have e : max (X.p x - γ * X.q x) 0 = X.q x * max (X.p x / X.q x - γ) 0 := by
        rw [mul_max_of_nonneg _ _ hx.le, mul_zero]; congr 1; field_simp
      rw [e]; ring
    · simp [hx, (hpq x hx).1, (hpq x hx).2]
  rw [ht_eq]
  have step2 : ∫ γ in Set.Ioi (0:ℝ), w0 γ * (X.toPair.hockey γ - trivCurve γ) =
      ∫ γ in Set.Ioi (0:ℝ), ∑ x, w0 γ * (if 0 < X.q x then X.q x *
        (max (X.p x / X.q x - γ) 0 - max (1 - γ) 0) else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun γ hγ => ?_)
    simp only [step1 γ (le_of_lt hγ), Finset.mul_sum]
  rw [step2, integral_finsetSum]
  · have step3 : ∀ x : Fin X.n, ∫ γ in Set.Ioi (0:ℝ), w0 γ * (if 0 < X.q x then X.q x *
        (max (X.p x / X.q x - γ) 0 - max (1 - γ) 0) else 0) =
        (if 0 < X.q x then X.q x * fEx (X.p x / X.q x) else 0) - gg 0 * (X.p x - X.q x) := by
      intro x
      by_cases hx : 0 < X.q x
      · simp only [hx, if_true]
        rw [(term _ _ _ (div_nonneg (hp0 x) hx.le) zero_le_one).2]
        have := fEx_one
        have e : X.q x * (X.p x / X.q x - 1) = X.p x - X.q x := by field_simp
        have e2 : X.q x * ((fEx (X.p x / X.q x) - fEx 0 - X.p x / X.q x * gg 0) -
            (fEx 1 - fEx 0 - 1 * gg 0)) =
            X.q x * fEx (X.p x / X.q x) - gg 0 * (X.q x * (X.p x / X.q x - 1)) := by
          rw [this]; ring
        rw [e2, e]
      · simp [hx, (hpq x hx).1, (hpq x hx).2]
    simp only [step3]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hX.1.2, hX.2.1.2]
    unfold fdivCl
    simp
  · intro x _
    by_cases hx : 0 < X.q x
    · simp only [hx, if_true]
      exact (term _ _ _ (div_nonneg (hp0 x) hx.le) zero_le_one).1
    · simp [hx]

end SG
section SH

lemma sumX (F : Fin 4 → ℝ) : ∑ x : Fin exX.n, F x = F 0 + F 1 + F 2 + F 3 := Fin.sum_univ_four F
lemma sumY (F : Fin 4 → ℝ) : ∑ x : Fin exY.n, F x = F 0 + F 1 + F 2 + F 3 := Fin.sum_univ_four F
lemma sumZ (F : Fin 2 → ℝ) : ∑ x : Fin exZ.n, F x = F 0 + F 1 := Fin.sum_univ_two F

lemma exX_fin : exX.IsFin := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · fin_cases i <;> simp [exX] <;> norm_num
  · erw [sumX]; simp [exX]; norm_num
  · simp [exX, unif]
  · erw [sumX]; simp [exX, unif]; norm_num
  · simp [exX, unif] at hi

lemma exY_fin : exY.IsFin := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · fin_cases i <;> simp [exY] <;> norm_num
  · erw [sumY]; simp [exY]; norm_num
  · simp [exY, unif]
  · erw [sumY]; simp [exY, unif]; norm_num
  · simp [exY, unif] at hi

lemma exZ_fin : exZ.IsFin := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · fin_cases i <;> simp [exZ] <;> norm_num
  · erw [sumZ]; simp [exZ]; norm_num
  · simp [exZ, unif]
  · erw [sumZ]; simp [exZ, unif]; norm_num
  · simp [exZ, unif] at hi

lemma fdivX : fdivCl fEx exX = (Real.sqrt 17 - 1) / 8 := by
  have h : Real.sqrt (((2:ℝ) - 1) ^ 2 + 1 / 16) = Real.sqrt 17 / 4 := by
    rw [show ((2:ℝ) - 1) ^ 2 + 1 / 16 = 17 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : Real.sqrt (((0:ℝ) - 1) ^ 2 + 1 / 16) = Real.sqrt 17 / 4 := by
    rw [show ((0:ℝ) - 1) ^ 2 + 1 / 16 = 17 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := fEx_one
  unfold fdivCl
  erw [sumX]
  simp [exX, unif, fEx]
  norm_num
  ring

lemma fdivY : fdivCl fEx exY = 2 / 5 := by
  unfold fdivCl
  erw [sumY]
  simp [exY, unif, fEx]
  norm_num

lemma mx (a : ℝ) (h : 0 ≤ a) : max a 0 = a := max_eq_left h
lemma mz (a : ℝ) (h : a ≤ 0) : max a 0 = 0 := max_eq_right h

lemma tensor_QOK (A B : Pair) (hA : QOK A) (hB : QOK B) : QOK (A.tensor B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hA.rho.kronecker hB.rho
  · exact hA.sig.kronecker hB.sig
  · unfold Pair.tensor; simp [Matrix.trace_kronecker, hA.trr, hB.trr]
  · unfold Pair.tensor; simp [Matrix.trace_kronecker, hA.trs, hB.trs]

lemma toPair_QOK (X : CPair) (hX : X.IsFin) : QOK X.toPair := by
  have h := toPair_IsQ X hX
  exact ⟨h.1.1.1, h.1.2.1, h.1.1.2, h.1.2.2⟩

lemma tens_hk (A : Pair) (γ : ℝ) (hγ : 0 ≤ γ) (hA : A.IsState) :
    (A.tensor exZ.toPair).hockey γ = 3 / 5 * A.hockey (5 * γ / 6) + 2 / 5 * A.hockey (5 * γ / 4) := by
  rw [tensor_hockey A hA exZ exZ_fin.1.1 exZ_fin.2.1.1 γ hγ]
  erw [sumZ]
  simp [exZ, unif]
  norm_num
  have e1 : γ * (1 / 2) / (3 / 5) = 5 * γ / 6 := by ring
  have e2 : γ * (1 / 2) / (2 / 5) = 5 * γ / 4 := by ring
  rw [e1, e2]

lemma curveX (s : ℝ) : exX.curve s = max (1/2 - s * (1/4)) 0 + max (1/4 - s * (1/4)) 0 +
    max (1/4 - s * (1/4)) 0 + max (0 - s * (1/4)) 0 := by
  unfold CPair.curve
  erw [sumX]
  simp [exX, unif]

lemma curveY (s : ℝ) : exY.curve s = max (2/5 - s * (1/4)) 0 + max (2/5 - s * (1/4)) 0 +
    max (1/10 - s * (1/4)) 0 + max (1/10 - s * (1/4)) 0 := by
  unfold CPair.curve
  erw [sumY]
  simp [exY, unif]

set_option maxHeartbeats 4000000 in
lemma lorenz_ex : LorenzGE (exX.toPair.tensor exZ.toPair) (exY.toPair.tensor exZ.toPair) := by
  have hX := toPair_IsQ exX exX_fin
  have hY := toPair_IsQ exY exY_fin
  have hZ := toPair_IsQ exZ exZ_fin
  refine hockey_lorenz _ _ (tensor_QOK _ _ (toPair_QOK _ exX_fin) (toPair_QOK _ exZ_fin))
    (tensor_QOK _ _ (toPair_QOK _ exY_fin) (toPair_QOK _ exZ_fin)) (fun γ hγ => ?_)
  rw [tens_hk _ γ hγ hX.1, tens_hk _ γ hγ hY.1]
  simp only [hockey_toPair, curveX, curveY]
  rcases le_total γ (8/25) with h0 | h0
  · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
    have t1 := mx (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
    have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
    have t3 := mx (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
    have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
    have t5 := mx (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
    have t6 := mx (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
    have t7 := mx (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
    have t8 := mx (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
    have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
    simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
    linarith
  · rcases le_total γ (12/25) with h1 | h1
    · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
      have t1 := mx (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
      have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
      have t3 := mx (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
      have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
      have t5 := mx (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
      have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
      have t7 := mx (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
      have t8 := mx (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
      have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
      simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
      linarith
    · rcases le_total γ (4/5) with h2 | h2
      · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
        have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
        have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
        have t3 := mx (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
        have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
        have t5 := mx (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
        have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
        have t7 := mx (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
        have t8 := mx (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
        have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
        simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
        linarith
      · rcases le_total γ (6/5) with h3 | h3
        · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
          have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
          have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
          have t3 := mx (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
          have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
          have t5 := mx (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
          have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
          have t7 := mx (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
          have t8 := mz (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
          have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
          simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
          linarith
        · rcases le_total γ (32/25) with h4 | h4
          · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
            have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
            have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
            have t3 := mz (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
            have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
            have t5 := mx (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
            have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
            have t7 := mx (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
            have t8 := mz (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
            have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
            simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
            linarith
          · rcases le_total γ (8/5) with h5 | h5
            · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
              have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
              have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
              have t3 := mz (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
              have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
              have t5 := mz (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
              have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
              have t7 := mx (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
              have t8 := mz (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
              have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
              simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
              linarith
            · rcases le_total γ (48/25) with h6 | h6
              · have t0 := mx (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
                have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
                have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
                have t3 := mz (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
                have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
                have t5 := mz (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
                have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
                have t7 := mz (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
                have t8 := mz (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
                have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
                simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
                linarith
              · rcases le_total γ (12/5) with h7 | h7
                · have t0 := mz (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t2 := mx (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t3 := mz (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t5 := mz (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t7 := mz (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t8 := mz (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
                  linarith
                · have t0 := mz (2 / 5 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t1 := mz (1 / 10 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t2 := mz (1 / 2 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t3 := mz (1 / 4 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t4 := mz (0 - 5 * γ / 6 * (1 / 4)) (by linarith)
                  have t5 := mz (2 / 5 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t6 := mz (1 / 10 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t7 := mz (1 / 2 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t8 := mz (1 / 4 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  have t9 := mz (0 - 5 * γ / 4 * (1 / 4)) (by linarith)
                  simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
                  linarith


lemma curve1X : exX.curve 1 = 1 / 4 := by
  rw [curveX]; norm_num [max_def]

lemma curve1Y : exY.curve 1 = 3 / 10 := by
  rw [curveY]; norm_num [max_def]

lemma sqrt_lt : (Real.sqrt 17 - 1) / 8 < 2 / 5 := by
  have : Real.sqrt 17 < 21 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end SH
end E1
end CatalyticLorenzRE

theorem solution :
    CatalyticLorenzRE.IsQLD (CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx)) ∧
    (∀ A B : CatalyticLorenzRE.Pair, A.IsQ → B.IsQ →
      |CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx) A -
          CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx) B| ≤
        (1 + 4 / Real.sqrt 17) *
          CatalyticLorenzRE.supNorm (fun γ => A.hockey γ - B.hockey γ)) ∧
    CatalyticLorenzRE.LorenzCont
      (CatalyticLorenzRE.restr (CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx))) ∧
    (∀ X : CatalyticLorenzRE.CPair, X.IsFin →
      CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx) X.toPair =
        CatalyticLorenzRE.fdivCl CatalyticLorenzRE.fEx X) ∧
    CatalyticLorenzRE.LorenzGE (CatalyticLorenzRE.exX.toPair.tensor CatalyticLorenzRE.exZ.toPair)
      (CatalyticLorenzRE.exY.toPair.tensor CatalyticLorenzRE.exZ.toPair) ∧
    CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx) CatalyticLorenzRE.exX.toPair =
      (Real.sqrt 17 - 1) / 8 ∧
    CatalyticLorenzRE.htFdiv (CatalyticLorenzRE.d2 CatalyticLorenzRE.fEx) CatalyticLorenzRE.exY.toPair =
      2 / 5 ∧
    (Real.sqrt 17 - 1) / 8 < 2 / 5 ∧
    CatalyticLorenzRE.exX.curve 1 = 1 / 4 ∧ CatalyticLorenzRE.exY.curve 1 = 3 / 10 ∧
      CatalyticLorenzRE.exX.curve 1 < CatalyticLorenzRE.exY.curve 1 := by
  refine ⟨CatalyticLorenzRE.E1.qld, fun A B hA hB => CatalyticLorenzRE.E1.lip A B hA hB,
    CatalyticLorenzRE.E1.lorenzCont, fun X hX => CatalyticLorenzRE.E1.cl_eq X hX,
    CatalyticLorenzRE.E1.lorenz_ex, ?_, ?_, CatalyticLorenzRE.E1.sqrt_lt,
    CatalyticLorenzRE.E1.curve1X, CatalyticLorenzRE.E1.curve1Y, ?_⟩
  · rw [CatalyticLorenzRE.E1.cl_eq _ CatalyticLorenzRE.E1.exX_fin]; exact CatalyticLorenzRE.E1.fdivX
  · rw [CatalyticLorenzRE.E1.cl_eq _ CatalyticLorenzRE.E1.exY_fin]; exact CatalyticLorenzRE.E1.fdivY
  · rw [CatalyticLorenzRE.E1.curve1X, CatalyticLorenzRE.E1.curve1Y]; norm_num
