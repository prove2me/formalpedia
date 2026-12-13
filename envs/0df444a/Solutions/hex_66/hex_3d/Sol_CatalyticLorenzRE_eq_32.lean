-- Prove2me | solution 1 for CatalyticLorenzRE.eq_32
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:07:26.150476+00:00
-- url     : https://prove2.me/submissions/7caee86b-7644-4230-84bb-56412094df9e

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E32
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

section approx
variable {h : ℝ → ℝ} {R : ℝ} (hA : Adm h R) (n : ℕ)

noncomputable def Dl (R : ℝ) (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
noncomputable def sk (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := (k : ℝ) * Dl R n
noncomputable def Hk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := h (sk R n k)
noncomputable def Bk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (Hk h R n (k - 1) - Hk h R n k) / Dl R n
noncomputable def mk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := Bk h R n k - Bk h R n (k + 1)

include hA

lemma Dl_pos : 0 < Dl R n := div_pos hA.hR (by positivity)

lemma sk_nonneg (k : ℕ) : 0 ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk; positivity

lemma sk_succ (k : ℕ) : sk R n (k + 1) = sk R n k + Dl R n := by
  unfold sk; push_cast; ring

lemma sk_top : sk R n (n + 1) = R := by
  unfold sk Dl
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sk_mono {j k : ℕ} (hjk : j ≤ k) : sk R n j ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

lemma Hk_zero_of {k : ℕ} (hk : n + 1 ≤ k) : Hk h R n k = 0 := by
  apply hA.van
  have := sk_mono hA n hk
  have t := sk_top hA n
  linarith

lemma Hk_anti {j k : ℕ} (hjk : j ≤ k) : Hk h R n k ≤ Hk h R n j :=
  hA.anti (Set.mem_Ici.2 (sk_nonneg hA n j)) (Set.mem_Ici.2 (sk_nonneg hA n k)) (sk_mono hA n hjk)

lemma Hk_nonneg (k : ℕ) : 0 ≤ Hk h R n k := by
  have := Hk_anti hA n (le_max_left k (n + 1))
  have h2 := Hk_zero_of hA n (le_max_right k (n + 1))
  linarith

lemma Bk_succ (k : ℕ) : Bk h R n (k + 1) * Dl R n = Hk h R n k - Hk h R n (k + 1) := by
  have := Dl_pos hA n
  unfold Bk
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
  field_simp

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk h R n k := by
  have := Dl_pos hA n
  cases k with
  | zero => simp [Bk]
  | succ k =>
    have h1 := Bk_succ hA n k
    have h2 := Hk_anti hA n (Nat.le_succ k)
    by_contra hneg
    push Not at hneg
    nlinarith

lemma Bk_zero_top : Bk h R n (n + 2) = 0 := by
  have h1 := Bk_succ hA n (n + 1)
  rw [Hk_zero_of hA n (le_refl _), Hk_zero_of hA n (Nat.le_succ _)] at h1
  have := Dl_pos hA n
  have : Bk h R n (n + 1 + 1) * Dl R n = 0 := by simpa using h1
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

lemma Bk_top : Bk h R n (n + 1) = (Hk h R n n - 0) / Dl R n := by
  unfold Bk
  simp [Hk_zero_of hA n (le_refl (n + 1))]

lemma Bk_one_le : Bk h R n 1 ≤ 1 := by
  have := Dl_pos hA n
  have h1 := Bk_succ hA n 0
  have h2 := hA.lip (sk R n 0) (sk R n 1) (sk_nonneg hA n 0) (sk_mono hA n (Nat.zero_le 1))
  have h3 : sk R n 1 - sk R n 0 = Dl R n := by rw [sk_succ hA n 0]; ring
  unfold Hk at h1
  by_contra hneg
  push Not at hneg
  nlinarith

lemma Bk_anti (k : ℕ) : Bk h R n (k + 1) ≤ Bk h R n k := by
  have hD := Dl_pos hA n
  cases k with
  | zero => simpa [Bk] using Bk_one_le hA n
  | succ k =>
    have e1 := Bk_succ hA n k
    have e2 := Bk_succ hA n (k + 1)
    -- convexity at s_k, s_{k+1}, s_{k+2}
    have hc := hA.conv.2 (Set.mem_Ici.2 (sk_nonneg hA n k)) (Set.mem_Ici.2 (sk_nonneg hA n (k + 2)))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hs : (1/2 : ℝ) • sk R n k + (1/2 : ℝ) • sk R n (k + 2) = sk R n (k + 1) := by
      rw [sk_succ hA n (k + 1), sk_succ hA n k]; simp only [smul_eq_mul]; ring
    rw [hs] at hc
    simp only [smul_eq_mul] at hc
    unfold Hk at e1 e2
    by_contra hneg
    push Not at hneg
    have : (Bk h R n (k + 1 + 1) - Bk h R n (k + 1)) * Dl R n > 0 := by nlinarith
    nlinarith

lemma mk_nonneg (k : ℕ) : 0 ≤ mk h R n k := by
  unfold mk; linarith [Bk_anti hA n k]

-- the key telescoping identity
lemma T_identity (γ : ℝ) : ∀ d i : ℕ, i + d = n + 2 → 1 ≤ i →
    ∑ j ∈ Finset.Ico i (n + 2), mk h R n j * (sk R n j - γ) =
      Hk h R n i + Bk h R n i * (sk R n i - γ) := by
  intro d
  induction d with
  | zero =>
    intro i hi hi1
    have : i = n + 2 := by omega
    subst this
    simp [Hk_zero_of hA n (by omega : n + 1 ≤ n + 2), Bk_zero_top hA n]
  | succ d ih =>
    intro i hi hi1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n + 2)]
    rw [ih (i + 1) (by omega) (by omega)]
    have e := Bk_succ hA n i
    have hs := sk_succ hA n i
    unfold mk
    rw [hs]
    linear_combination e

noncomputable def Xn (h : ℝ → ℝ) (R : ℝ) (n : ℕ) : CPair :=
  ⟨n + 2, fun j => mk h R n j * sk R n j, fun j => mk h R n j⟩

lemma sum_q : ∑ j : Fin (n + 2), mk h R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j) (n + 2)]
  unfold mk
  rw [Finset.sum_range_sub' (fun k => Bk h R n k)]
  rw [Bk_zero_top hA n]
  simp [Bk]

lemma sum_p : ∑ j : Fin (n + 2), mk h R n j * sk R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j * sk R n j) (n + 2)]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2)]
  have h1 := T_identity hA n 0 (n + 1) 1 (by omega) le_rfl
  have e := Bk_succ hA n 0
  have hs1 : sk R n 1 = Dl R n := by rw [sk_succ hA n 0]; simp [sk]
  have hs0 : sk R n 0 = 0 := by simp [sk]
  simp only [sub_zero] at h1
  have hH0 : Hk h R n 0 = 1 := by simp only [Hk, hs0]; exact hA.h0
  have e' : Bk h R n 1 * Dl R n = Hk h R n 0 - Hk h R n 1 := e
  rw [hs0, mul_zero, zero_add, h1, hs1]
  linarith

lemma curve_eq (γ : ℝ) : (Xn h R n).curve γ = ∑ j ∈ Finset.range (n + 2),
    mk h R n j * max (sk R n j - γ) 0 := by
  unfold CPair.curve Xn
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun j => max (mk h R n j * sk R n j - γ * mk h R n j) 0) (n + 2)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := mk_nonneg hA n j
  rw [show mk h R n j * sk R n j - γ * mk h R n j = mk h R n j * (sk R n j - γ) by ring]
  rcases le_total (sk R n j - γ) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by nlinarith)]; ring
  · rw [max_eq_left h1, max_eq_left (by positivity)]

lemma curve_close (γ : ℝ) (hγ : 0 ≤ γ) : |(Xn h R n).curve γ - h γ| ≤ Dl R n := by
  have hD := Dl_pos hA n
  rw [curve_eq hA]
  by_cases hR : R ≤ γ
  · rw [hA.van γ hR]
    have : ∑ j ∈ Finset.range (n + 2), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      have t := sk_top hA n
      rw [max_eq_right (by linarith)]; ring
    rw [this]; simpa using hD.le
  · push Not at hR
    set i := ⌊γ / Dl R n⌋₊ with hi
    have hq : 0 ≤ γ / Dl R n := div_nonneg hγ hD.le
    have hi1 : (i : ℝ) ≤ γ / Dl R n := Nat.floor_le hq
    have hi2 : γ / Dl R n < i + 1 := Nat.lt_floor_add_one _
    have hsi : sk R n i ≤ γ := by
      unfold sk; rwa [le_div_iff₀ hD] at hi1
    have hsi1 : γ < sk R n (i + 1) := by
      rw [sk_succ hA n i]; unfold sk; rw [div_lt_iff₀ hD] at hi2; linarith
    have hin : i ≤ n := by
      have : γ / Dl R n < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ hD]; unfold Dl
        have : ((n:ℝ)+1) * (R/((n:ℝ)+1)) = R := by field_simp
        rw [this]; exact hR
      have : (i : ℝ) < n + 1 := lt_of_le_of_lt hi1 this
      have : i < n + 1 := by exact_mod_cast this
      omega
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => mk h R n j * max (sk R n j - γ) 0) (by omega : i + 1 ≤ n + 2)
    have hz : ∑ j ∈ Finset.range (i + 1), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      rw [max_eq_right (by linarith)]; ring
    have hT : ∑ j ∈ Finset.Ico (i + 1) (n + 2), mk h R n j * max (sk R n j - γ) 0 =
        Hk h R n (i + 1) + Bk h R n (i + 1) * (sk R n (i + 1) - γ) := by
      rw [← T_identity hA n γ (n + 2 - (i + 1)) (i + 1) (by omega) (by omega)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : i + 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have := sk_mono hA n hj'
      rw [max_eq_left (by linarith)]
    rw [hz, zero_add] at hsplit
    rw [← hsplit, hT]
    have e := Bk_succ hA n i
    have hl := hA.lip (sk R n i) (sk R n (i + 1)) (sk_nonneg hA n i) (sk_mono hA n (Nat.le_succ i))
    have hss := sk_succ hA n i
    have hb := Bk_nonneg hA n (i + 1)
    have h1 : h γ ≤ Hk h R n i := hA.anti (Set.mem_Ici.2 (sk_nonneg hA n i)) (Set.mem_Ici.2 hγ) hsi
    have h2 : Hk h R n (i + 1) ≤ h γ :=
      hA.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 (sk_nonneg hA n (i + 1))) hsi1.le
    have hp1 : 0 ≤ sk R n (i + 1) - γ := by linarith
    have hp2 : sk R n (i + 1) - γ ≤ Dl R n := by linarith
    have hp3 : Bk h R n (i + 1) * (sk R n (i + 1) - γ) ≤ Bk h R n (i + 1) * Dl R n :=
      mul_le_mul_of_nonneg_left hp2 hb
    have hp4 : 0 ≤ Bk h R n (i + 1) * (sk R n (i + 1) - γ) := mul_nonneg hb hp1
    unfold Hk at *
    rw [abs_le]; constructor <;> linarith

lemma exists_seq : ∃ Xs : ℕ → CPair, ApproxSeq h R Xs := by
  refine ⟨fun n => Xn h R n, fun n => ?_, ?_⟩
  · refine ⟨⟨fun j => mul_nonneg (mk_nonneg hA n j) (sk_nonneg hA n j), sum_p hA n⟩,
      ⟨fun j => mk_nonneg hA n j, sum_q hA n⟩, fun j => ?_⟩
    show mk h R n j * sk R n j ≤ R * mk h R n j
    have h1 := mk_nonneg hA n j
    have h2 : sk R n j ≤ R := by
      have := sk_mono hA n (by have hj : (j : ℕ) < n + 2 := j.2; omega : (j : ℕ) ≤ n + 1)
      have t := sk_top hA n
      linarith [this]
    nlinarith
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
    refine ⟨N, fun n hn γ hγ => ?_⟩
    refine (curve_close hA n γ hγ).trans ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : R / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    unfold Dl
    rw [div_le_iff₀ (by positivity)]
    linarith

end approx

lemma cp_eq (X Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (hXq : ∀ x, 0 ≤ X.q x)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = ∑ y, ∑ x, max (X.p x * Y.p y - γ * (X.q x * Y.q y)) 0 := by
  unfold cprodCl
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with hy
  · unfold CPair.curve
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
    congr 1
    field_simp
  · have : Y.p y = 0 := le_antisymm (not_lt.1 hy) (hYp y)
    refine (Finset.sum_eq_zero (fun x _ => ?_)).symm
    rw [this]
    exact max_eq_right (by nlinarith [mul_nonneg hγ (mul_nonneg (hXq x) (hYq y))])

lemma cp_symm (X Y : CPair) (hXp : ∀ y, 0 ≤ X.p y) (hXq : ∀ y, 0 ≤ X.q y)
    (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = cprodCl Y.curve X γ := by
  rw [cp_eq X Y hYp hYq hXq γ hγ, cp_eq Y X hXp hXq hYq γ hγ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [mul_comm (X.p x), mul_comm (X.q x)]

lemma cp_bound (f g : ℝ → ℝ) (Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y)
    (hs : ∑ y, Y.p y = 1) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ) (hfg : UnifClose f g δ) :
    |cprodCl f Y γ - cprodCl g Y γ| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hfg 0 le_rfl)
  unfold cprodCl
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |(if 0 < Y.p x then Y.p x * f (γ * Y.q x / Y.p x) else 0) -
        (if 0 < Y.p x then Y.p x * g (γ * Y.q x / Y.p x) else 0)|
      ≤ ∑ x, Y.p x * δ := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        split_ifs with hx
        · rw [← mul_sub, abs_mul, abs_of_nonneg hx.le]
          exact mul_le_mul_of_nonneg_left
            (hfg _ (div_nonneg (mul_nonneg hγ (hYq x)) hx.le)) hx.le
        · simpa using mul_nonneg (hYp x) hδ
    _ = δ := by rw [← Finset.sum_mul, hs, one_mul]

lemma prodLimit (h : ℝ → ℝ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    ProdLimit h X.curve γ (cprodCl h X γ) := by
  intro R S Xs Ys hXs hYs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := hXs.2 (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := hYs.2 (ε / 3) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  have xp := hXs.1 n
  have yp := hYs.1 n
  have a1 := cp_symm (Xs n) (Ys n) xp.1.1 xp.2.1.1 yp.1.1 yp.2.1.1 γ hγ
  have a2 := cp_bound (Ys n).curve X.curve (Xs n) xp.1.1 xp.2.1.1 xp.1.2 γ hγ _ h2
  have a3 := cp_symm X (Xs n) hX.1.1 hX.2.1.1 xp.1.1 xp.2.1.1 γ hγ
  have a4 := cp_bound (Xs n).curve h X hX.1.1 hX.2.1.1 hX.1.2 γ hγ _ h1
  rw [Real.dist_eq]
  rw [a3] at a2
  rw [a1]
  have := abs_sub_le (cprodCl (Ys n).curve (Xs n) γ) (cprodCl (Xs n).curve X γ) (cprodCl h X γ)
  linarith

lemma inLR_self (X : CPair) (hX : X.IsFin) : ∃ S : ℝ, X.InLR S := by
  refine ⟨∑ i, X.p i / X.q i, hX.1, hX.2.1, fun i => ?_⟩
  by_cases hq : X.q i = 0
  · simp [hq, hX.2.2 i hq]
  · have hqpos : 0 < X.q i := lt_of_le_of_ne (hX.2.1.1 i) (Ne.symm hq)
    have h1 : X.p i / X.q i ≤ ∑ j, X.p j / X.q j :=
      Finset.single_le_sum (f := fun j => X.p j / X.q j)
        (fun j _ => div_nonneg (hX.1.1 j) (hX.2.1.1 j)) (Finset.mem_univ i)
    rw [div_le_iff₀ hqpos] at h1
    linarith

lemma cprod_eq (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (X : CPair) (hX : X.IsFin) (γ : ℝ)
    (hγ : 0 ≤ γ) : cprod h X.curve γ = cprodCl h X γ := by
  have hex : ∃ v, ProdLimit h X.curve γ v := ⟨_, prodLimit h X hX γ hγ⟩
  have hc : ProdLimit h X.curve γ hex.choose := hex.choose_spec
  have e : cprod h X.curve γ = hex.choose := by
    unfold cprod; exact dif_pos hex
  rw [e]
  obtain ⟨Xs, hXs⟩ := exists_seq hA
  obtain ⟨S, hS⟩ := inLR_self X hX
  have hY : ApproxSeq X.curve S (fun _ => X) :=
    ⟨fun _ => hS, fun ε hε => ⟨0, fun n _ γ _ => by simpa using hε.le⟩⟩
  exact tendsto_nhds_unique (hc R S Xs (fun _ => X) hXs hY)
    (prodLimit h X hX γ hγ R S Xs (fun _ => X) hXs hY)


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

lemma main (A : Pair) (hA : A.IsQ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ ∧
      cprod A.hockey X.curve γ = (A.tensor X.toPair).hockey γ := by
  have hQ : QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  have hadm := adm_hockey A hQ R hR0 hR
  have h1 : (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ :=
    tensor_hockey A hA.1 X hX.1.1 hX.2.1.1 γ hγ
  exact ⟨h1, by rw [cprod_eq A.hockey R hadm X hX γ hγ, h1]⟩

end S4

end E32
end CatalyticLorenzRE

theorem solution (A : CatalyticLorenzRE.Pair) (hA : A.IsQ) (X : CatalyticLorenzRE.CPair)
    (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ = CatalyticLorenzRE.cprodCl A.hockey X γ ∧
      CatalyticLorenzRE.cprod A.hockey X.curve γ = (A.tensor X.toPair).hockey γ :=
  CatalyticLorenzRE.E32.main A hA X hX γ hγ
