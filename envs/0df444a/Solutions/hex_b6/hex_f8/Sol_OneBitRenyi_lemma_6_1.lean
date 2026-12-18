-- Prove2me | solution 1 for OneBitRenyi.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:34:37.52238+00:00
-- url     : https://prove2.me/submissions/46c785b3-9b19-4bbc-ab6e-87404a0adb49

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular

open Matrix Filter Topology MeasureTheory
open scoped ENNReal ComplexOrder

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L61

section generic

variable {E : Type*} [NormedAddCommGroup E]

lemma net_exists (S : Set E) (hS : IsCompact S) (η : ℝ) (hη : 0 < η) :
    ∃ F : Finset E, (↑F ⊆ S) ∧ ∀ x ∈ S, ∃ y ∈ F, ‖x - y‖ < η := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hS hη
  refine ⟨htf.toFinset, by simpa using hts, fun x hx => ?_⟩
  have := hcov hx
  rw [Set.mem_iUnion₂] at this
  obtain ⟨y, hy, hxy⟩ := this
  refine ⟨y, htf.mem_toFinset.mpr hy, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  exact hxy

lemma close_of_net (S : Set E) (F : Finset E) (η : ℝ)
    (hF : ∀ x ∈ S, ∃ y ∈ F, ‖x - y‖ < η) (f g : E → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (ε : ℝ) (hε : ∀ y ∈ F, |f y - g y| ≤ ε) : ∀ x ∈ S, |f x - g x| ≤ ε + 2 * L * η := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hF x hx
  have h1 := hf x y
  have h2 := hg x y
  have h3 := hε y hy
  have h4 : L * ‖x - y‖ ≤ L * η := mul_le_mul_of_nonneg_left hxy.le hL
  calc |f x - g x| = |(f x - f y) + (f y - g y) + (g y - g x)| := by ring_nf
    _ ≤ |f x - f y| + |f y - g y| + |g y - g x| := abs_add_three _ _ _
    _ ≤ L * ‖x - y‖ + ε + L * ‖x - y‖ := by
        have : |g y - g x| = |g x - g y| := abs_sub_comm _ _
        linarith
    _ ≤ ε + 2 * L * η := by linarith

lemma sSup_close (S : Set E) (hne : S.Nonempty) (f g : E → ℝ) (hfb : BddAbove (f '' S))
    (hgb : BddAbove (g '' S)) (δ : ℝ) (h : ∀ x ∈ S, |f x - g x| ≤ δ) :
    |sSup (f '' S) - sSup (g '' S)| ≤ δ := by
  rw [abs_sub_le_iff]
  constructor
  · have : sSup (f '' S) ≤ sSup (g '' S) + δ := by
      apply csSup_le (hne.image f)
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (abs_sub_le_iff.mp (h x hx)).1
      have h2 : g x ≤ sSup (g '' S) := le_csSup hgb ⟨x, hx, rfl⟩
      linarith
    linarith
  · have : sSup (g '' S) ≤ sSup (f '' S) + δ := by
      apply csSup_le (hne.image g)
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (abs_sub_le_iff.mp (h x hx)).2
      have h2 : f x ≤ sSup (f '' S) := le_csSup hfb ⟨x, hx, rfl⟩
      linarith
    linarith

end generic

section adm

variable {K : ℕ}

/-- The admissible coefficient matrices, as a subset of the normed space `Fin K → Fin K → ℂ`. -/
def Adm : Set (Fin K → Fin K → ℂ) := {A | Admissible (Matrix.of A)}

lemma entry_le (A : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) : ‖A i j‖ ≤ hsNorm A := by
  have h1 : ‖A i j‖ ^ 2 ≤ hsNorm A ^ 2 := by
    unfold hsNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))]
    have := Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2)
      (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp h1

lemma Adm_compact : IsCompact (Adm (K := K)) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have e : Adm (K := K) = (⋂ i, ⋂ j, {A : Fin K → Fin K → ℂ | star (A j i) = A i j}) ∩
        {A | ∑ i, A i i = 0} ∩ {A | Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) = 1} := by
      ext A
      simp only [Adm, Admissible, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.IsHermitian, hsNorm, Matrix.trace, Matrix.diag, Matrix.of_apply, and_assoc]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i j => ?_, h2, h3⟩
        have := congrFun (congrFun h1 i) j
        simpa [Matrix.conjTranspose_apply] using this
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, h3⟩
        ext i j
        simpa [Matrix.conjTranspose_apply] using h1 i j
    rw [e]
    refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_).inter
      (isClosed_eq ?_ continuous_const)).inter (isClosed_eq ?_ continuous_const)
    · fun_prop
    · fun_prop
    · fun_prop
    · apply Continuous.sqrt
      fun_prop
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have := entry_le (Matrix.of A) i j
    rw [hA.2.2] at this
    exact this

end adm

section ops

variable {Γ : Type*} [Group Γ] [DecidableEq Γ]

lemma opNorm_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : 0 ≤ opNorm M :=
  norm_nonneg _

lemma opNorm_smul' {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm
  rw [map_smul]
  exact norm_smul _ _

lemma opNorm_sum' {ι κ : Type*} [Fintype ι] [DecidableEq ι] (t : Finset κ) (f : κ → Matrix ι ι ℂ) :
    opNorm (∑ i ∈ t, f i) ≤ ∑ i ∈ t, opNorm (f i) := by
  unfold opNorm
  rw [map_sum]
  exact norm_sum_le _ _

lemma opNorm_sub_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    |opNorm X - opNorm Y| ≤ opNorm (X - Y) := by
  unfold opNorm
  rw [map_sub]
  exact abs_norm_sub_norm_le _ _

lemma opNorm_unitary' {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : opNorm U ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · unfold opNorm
    have : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U = 0 := by
      ext v i
      exact h.elim i
    rw [this, norm_zero]
    exact zero_le_one
  · have hT : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U ∈
        unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
      rw [Unitary.mem_iff]
      rw [← map_star, ← map_mul, ← map_mul, (Matrix.mem_unitaryGroup_iff'.mp hU),
        (Matrix.mem_unitaryGroup_iff.mp hU), map_one]
      exact ⟨rfl, rfl⟩
    unfold opNorm
    rw [CStarRing.norm_of_mem_unitary hT]

lemma leftReg_norm (g : Γ) : ‖leftReg g‖ ≤ 1 := by
  unfold leftReg
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- A generic "evaluation" bound: `|‖Σ a_k X_k‖ - ‖Σ b_k X_k‖| ≤ Σ |a_k - b_k|` for contractions. -/
lemma lip_gen {κ : Type*} [Fintype κ] {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (X : κ → V) (hX : ∀ k, ‖X k‖ ≤ 1) (a b : κ → ℂ) :
    |‖∑ k, a k • X k‖ - ‖∑ k, b k • X k‖| ≤ ∑ k, ‖a k - b k‖ := by
  refine le_trans (abs_norm_sub_norm_le _ _) ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => ?_))
  rw [norm_smul]
  have := hX k
  have := norm_nonneg (a k - b k)
  nlinarith

variable {K : ℕ} (s : Fin K → Γ)

/-- `F_ρ(A) = ‖Σ a_ij ρ(s_i⁻¹ s_j)‖`. -/
noncomputable def FF {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ)
    (A : Fin K → Fin K → ℂ) : ℝ :=
  opNorm (∑ i, ∑ j, A i j • ρ ((s i)⁻¹ * s j))

/-- `F_λ(A) = ‖Σ a_ij λ_G(s_i⁻¹ s_j)‖`. -/
noncomputable def FR (A : Fin K → Fin K → ℂ) : ℝ :=
  ‖∑ i, ∑ j, A i j • leftReg ((s i)⁻¹ * s j)‖

lemma pi_entry (A : Fin K → Fin K → ℂ) (i j : Fin K) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (norm_le_pi_norm (A i) j) (norm_le_pi_norm A i)

lemma sum_entry_le (A : Fin K → Fin K → ℂ) : ∑ p : Fin K × Fin K, ‖A p.1 p.2‖ ≤ (K : ℝ) ^ 2 * ‖A‖ := by
  calc ∑ p : Fin K × Fin K, ‖A p.1 p.2‖ ≤ ∑ p : Fin K × Fin K, ‖A‖ :=
        Finset.sum_le_sum (fun p _ => pi_entry A p.1 p.2)
    _ = (K : ℝ) ^ 2 * ‖A‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

lemma FF_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ) (A : Fin K → Fin K → ℂ) :
    FF s ρ A = ‖∑ p : Fin K × Fin K, A p.1 p.2 •
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ ((s p.1)⁻¹ * s p.2))‖ := by
  unfold FF opNorm
  rw [map_sum, Fintype.sum_prod_type]
  simp_rw [map_sum, map_smul]

lemma FR_eq (A : Fin K → Fin K → ℂ) :
    FR s A = ‖∑ p : Fin K × Fin K, A p.1 p.2 • leftReg ((s p.1)⁻¹ * s p.2)‖ := by
  unfold FR
  rw [Fintype.sum_prod_type]

lemma FF_lip {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (A B : Fin K → Fin K → ℂ) :
    |FF s ρ A - FF s ρ B| ≤ (K : ℝ) ^ 2 * ‖A - B‖ := by
  rw [FF_eq, FF_eq]
  have hX : ∀ p : Fin K × Fin K,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ ((s p.1)⁻¹ * s p.2))‖ ≤ 1 :=
    fun p => opNorm_unitary' _ (hρ _)
  have h1 := lip_gen (fun p : Fin K × Fin K =>
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ ((s p.1)⁻¹ * s p.2))) hX
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  refine le_trans h1 ?_
  have h2 := sum_entry_le (A - B)
  have e : ∑ p : Fin K × Fin K, ‖A p.1 p.2 - B p.1 p.2‖ = ∑ p : Fin K × Fin K, ‖(A - B) p.1 p.2‖ := rfl
  rw [e]
  exact h2

lemma FR_lip (A B : Fin K → Fin K → ℂ) : |FR s A - FR s B| ≤ (K : ℝ) ^ 2 * ‖A - B‖ := by
  rw [FR_eq, FR_eq]
  have hX : ∀ p : Fin K × Fin K, ‖leftReg ((s p.1)⁻¹ * s p.2)‖ ≤ 1 := fun p => leftReg_norm _
  have h1 := lip_gen (fun p : Fin K × Fin K => leftReg ((s p.1)⁻¹ * s p.2)) hX
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  refine le_trans h1 ?_
  have h2 := sum_entry_le (A - B)
  have e : ∑ p : Fin K × Fin K, ‖A p.1 p.2 - B p.1 p.2‖ = ∑ p : Fin K × Fin K, ‖(A - B) p.1 p.2‖ := rfl
  rw [e]
  exact h2

lemma FF_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ) : FF s ρ 0 = 0 := by
  unfold FF opNorm
  simp

lemma FR_zero : FR s 0 = 0 := by
  unfold FR
  simp

/-- The group-algebra element `z_A = Σ a_ij (s_i⁻¹ s_j)`. -/
noncomputable def zA (A : Fin K → Fin K → ℂ) : Γ →₀ ℂ :=
  ∑ i, ∑ j, A i j • Finsupp.single ((s i)⁻¹ * s j) (1 : ℂ)

lemma repOp_lc {ι : Type*} (ρ : Γ → Matrix ι ι ℂ) (z : Γ →₀ ℂ) :
    repOp ρ z = Finsupp.linearCombination ℂ ρ z := by
  rw [Finsupp.linearCombination_apply]
  rfl

lemma regOp_lc (z : Γ →₀ ℂ) : regOp z = Finsupp.linearCombination ℂ leftReg z := by
  rw [Finsupp.linearCombination_apply]
  rfl

lemma repOp_zA {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ)
    (A : Fin K → Fin K → ℂ) : opNorm (repOp ρ (zA s A)) = FF s ρ A := by
  rw [repOp_lc]
  unfold zA FF
  simp [map_sum, map_smul, Finsupp.linearCombination_single]

lemma regOp_zA (A : Fin K → Fin K → ℂ) : ‖regOp (zA s A)‖ = FR s A := by
  rw [regOp_lc]
  unfold zA FR
  simp [map_sum, map_smul, Finsupp.linearCombination_single]

lemma Adm_norm_le (A : Fin K → Fin K → ℂ) (hA : A ∈ Adm (K := K)) : ‖A‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have := entry_le (Matrix.of A) i j
  rw [hA.2.2] at this
  exact this

lemma FF_bdd {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) : BddAbove (FF s ρ '' Adm (K := K)) := by
  refine ⟨(K : ℝ) ^ 2, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have h := FF_lip s ρ hρ A 0
  rw [FF_zero, sub_zero, sub_zero] at h
  have h2 := Adm_norm_le A hA
  have h3 : (K : ℝ) ^ 2 * ‖A‖ ≤ (K : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
    nlinarith
  exact le_trans (le_abs_self _) (le_trans h h3)

lemma FR_bdd : BddAbove (FR s '' Adm (K := K)) := by
  refine ⟨(K : ℝ) ^ 2, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have h := FR_lip s A 0
  rw [FR_zero, sub_zero, sub_zero] at h
  have h2 := Adm_norm_le A hA
  have h3 : (K : ℝ) ^ 2 * ‖A‖ ≤ (K : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
    nlinarith
  exact le_trans (le_abs_self _) (le_trans h h3)

lemma gammaRep_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ) :
    gammaRep ρ s = sSup (FF s ρ '' Adm (K := K)) := rfl

lemma gammaReg_eq : gammaReg s = sSup (FR s '' Adm (K := K)) := rfl

end ops

section approx

variable {E : Type*} [NormedAddCommGroup E]

lemma approx (S : Set E) (hS : IsCompact S) (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset E, ↑F ⊆ S ∧ ∀ f g : E → ℝ, (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
      (∀ x y, |g x - g y| ≤ L * ‖x - y‖) → (∀ y ∈ F, |f y - g y| ≤ ε) →
      ∀ x ∈ S, |f x - g x| ≤ 2 * ε := by
  have hη : 0 < ε / (2 * (L + 1)) := by positivity
  obtain ⟨F, hFS, hF⟩ := net_exists S hS _ hη
  refine ⟨F, hFS, fun f g hf hg hfg x hx => ?_⟩
  have := close_of_net S F _ hF f g L hL hf hg ε hfg x hx
  have h2 : 2 * L * (ε / (2 * (L + 1))) ≤ ε := by
    rw [show 2 * L * (ε / (2 * (L + 1))) = ε * (L / (L + 1)) by field_simp]
    have : L / (L + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  linarith

end approx

section gamma

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] {K : ℕ} (s : Fin K → Γ)

lemma det_gamma (m : ℕ → ℕ) (π : ∀ n, Γ →* Matrix.unitaryGroup (Fin (m n)) ℂ)
    (h : StronglyConverges (fun n g => (π n g).1)) :
    Tendsto (fun n => gammaRep (fun g => (π n g).1) s) atTop (𝓝 (gammaReg s)) := by
  rcases (Adm (K := K)).eq_empty_or_nonempty with he | hne
  · simp_rw [gammaRep_eq, gammaReg_eq, he, Set.image_empty, Real.sSup_empty]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hFS, hF⟩ := approx (Adm (K := K)) Adm_compact ((K : ℝ) ^ 2) (by positivity)
      (ε / 4) (by positivity)
    have hev : ∀ᶠ n in atTop, ∀ y ∈ F, |FF s (fun g => (π n g).1) y - FR s y| ≤ ε / 4 := by
      rw [Filter.eventually_all_finset]
      intro y _
      have ht := h (zA s y)
      simp only [repOp_zA, regOp_zA] at ht
      have := Metric.tendsto_nhds.mp ht (ε / 4) (by positivity)
      exact this.mono (fun n hn => by rw [Real.dist_eq] at hn; exact hn.le)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, gammaRep_eq, gammaReg_eq]
    have hu := hF (FF s (fun g => (π n g).1)) (FR s) (FF_lip s _ (fun g => (π n g).2)) (FR_lip s)
      (hN n hn)
    have := sSup_close (Adm (K := K)) hne _ _ (FF_bdd s _ (fun g => (π n g).2)) (FR_bdd s)
      (2 * (ε / 4)) hu
    linarith

lemma prob_gamma (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (m' : ℕ → ℕ) (π' : ∀ n, Ω n → Γ →* Matrix.unitaryGroup (Fin (m' n)) ℂ)
    (h : StronglyConvergesInProb P (fun n ω g => (π' n ω g).1)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => P n {ω | δ < |gammaRep (fun g => (π' n ω g).1) s - gammaReg s|})
      atTop (𝓝 0) := by
  rcases (Adm (K := K)).eq_empty_or_nonempty with he | hne
  · have : ∀ n, {ω : Ω n | δ < |gammaRep (fun g => (π' n ω g).1) s - gammaReg s|} = ∅ := by
      intro n
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [gammaRep_eq, gammaReg_eq, he, Set.image_empty, Set.image_empty, Real.sSup_empty,
        sub_zero, abs_zero]
      exact hδ.le
    simp_rw [this, measure_empty]
    exact tendsto_const_nhds
  · obtain ⟨F, hFS, hF⟩ := approx (Adm (K := K)) Adm_compact ((K : ℝ) ^ 2) (by positivity)
      (δ / 4) (by positivity)
    have hsub : ∀ n, {ω : Ω n | δ < |gammaRep (fun g => (π' n ω g).1) s - gammaReg s|} ⊆
        ⋃ y ∈ F, {ω | δ / 4 < |FF s (fun g => (π' n ω g).1) y - FR s y|} := by
      intro n ω hω
      by_contra hc
      simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, not_lt] at hc
      have hu := hF (FF s (fun g => (π' n ω g).1)) (FR s) (FF_lip s _ (fun g => (π' n ω g).2))
        (FR_lip s) (fun y hy => hc y hy)
      have := sSup_close (Adm (K := K)) hne _ _ (FF_bdd s _ (fun g => (π' n ω g).2)) (FR_bdd s)
        (2 * (δ / 4)) hu
      simp only [Set.mem_setOf_eq] at hω
      rw [gammaRep_eq, gammaReg_eq] at hω
      linarith
    have hbound : ∀ n, P n {ω : Ω n | δ < |gammaRep (fun g => (π' n ω g).1) s - gammaReg s|} ≤
        ∑ y ∈ F, P n {ω | δ / 4 < |FF s (fun g => (π' n ω g).1) y - FR s y|} :=
      fun n => le_trans (measure_mono (hsub n)) (measure_biUnion_finset_le _ _)
    have hterm : ∀ y ∈ F, Tendsto (fun n => P n {ω : Ω n | δ / 4 <
        |FF s (fun g => (π' n ω g).1) y - FR s y|}) atTop (𝓝 0) := by
      intro y _
      have := h (zA s y) (δ / 4) (by positivity)
      simp only [repOp_zA, regOp_zA] at this
      exact this
    have hsum := tendsto_finset_sum F hterm
    rw [Finset.sum_const_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le)
      hbound

end gamma

section linind

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] (T : Finset Γ)

noncomputable def GG {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ) (c : T → ℂ) :
    ℝ := opNorm (∑ g : T, c g • ρ g)

noncomputable def GR (c : T → ℂ) : ℝ := ‖∑ g : T, c g • leftReg (g : Γ)‖

def Sph : Set (T → ℂ) := {c | ‖c‖ = 1}

lemma Sph_compact : IsCompact (Sph T) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq continuous_norm continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun c hc => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq hc

lemma sum_le_card (c : T → ℂ) : ∑ g : T, ‖c g‖ ≤ (T.card : ℝ) * ‖c‖ := by
  calc ∑ g : T, ‖c g‖ ≤ ∑ g : T, ‖c‖ := Finset.sum_le_sum (fun g _ => norm_le_pi_norm c g)
    _ = (T.card : ℝ) * ‖c‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

lemma GG_lip {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (c c' : T → ℂ) :
    |GG T ρ c - GG T ρ c'| ≤ (T.card : ℝ) * ‖c - c'‖ := by
  have e : ∀ d : T → ℂ, GG T ρ d = ‖∑ g : T, d g • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ g)‖ := by
    intro d
    unfold GG opNorm
    rw [map_sum]
    simp_rw [map_smul]
  rw [e, e]
  have hX : ∀ g : T, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ g)‖ ≤ 1 :=
    fun g => opNorm_unitary' _ (hρ _)
  refine le_trans (lip_gen (fun g : T => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (ρ g)) hX c c') ?_
  have := sum_le_card T (c - c')
  simpa using this

lemma GR_lip (c c' : T → ℂ) : |GR T c - GR T c'| ≤ (T.card : ℝ) * ‖c - c'‖ := by
  unfold GR
  have hX : ∀ g : T, ‖leftReg (g : Γ)‖ ≤ 1 := fun g => leftReg_norm _
  refine le_trans (lip_gen (fun g : T => leftReg (g : Γ)) hX c c') ?_
  have := sum_le_card T (c - c')
  simpa using this

/-- `z_c = Σ_{g ∈ T} c_g g`. -/
noncomputable def zc (c : T → ℂ) : Γ →₀ ℂ := ∑ g : T, c g • Finsupp.single (g : Γ) (1 : ℂ)

lemma repOp_zc {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ) (c : T → ℂ) :
    opNorm (repOp ρ (zc T c)) = GG T ρ c := by
  rw [repOp_lc]
  unfold zc GG
  simp [map_sum, map_smul, Finsupp.linearCombination_single]

lemma regOp_zc (c : T → ℂ) : ‖regOp (zc T c)‖ = GR T c := by
  rw [regOp_lc]
  unfold zc GR
  simp [map_sum, map_smul, Finsupp.linearCombination_single]

lemma GR_ge (c : T → ℂ) (hc : c ∈ Sph T) : 1 ≤ GR T c := by
  have hc1 : ‖c‖ = 1 := hc
  rcases isEmpty_or_nonempty T with hT | hT
  · exfalso
    have : c = 0 := by ext g; exact hT.elim g
    rw [this, norm_zero] at hc1
    exact zero_ne_one hc1
  obtain ⟨g0, -, hg0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset T) Finset.univ_nonempty
    (fun b => ‖c b‖₊)
  have hnorm : ‖c g0‖ = 1 := by
    rw [← hc1, Pi.norm_def, hg0]
    rfl
  set δe : L2 Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have hδ : ‖δe‖ = 1 := by
    rw [lp.norm_single (by norm_num)]
    simp
  set X := (∑ g : T, c g • leftReg (g : Γ)) δe
  have hX : X (g0 : Γ) = c g0 := by
    simp only [X]
    rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single g0]
    · rw [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      have : (leftReg (g0 : Γ) δe) (g0 : Γ) = 1 := by
        show δe ((g0 : Γ)⁻¹ * g0) = 1
        rw [inv_mul_cancel]
        simp [δe, lp.single_apply]
      rw [this, mul_one]
    · intro b _ hb
      rw [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      have : (leftReg (b : Γ) δe) (g0 : Γ) = 0 := by
        show δe ((b : Γ)⁻¹ * g0) = 0
        have hne : (b : Γ)⁻¹ * g0 ≠ 1 := by
          intro h
          apply hb
          apply Subtype.ext
          have := (inv_mul_eq_one.mp h)
          exact this
        simp [δe, lp.single_apply, Pi.single_apply, hne]
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ‖X (g0 : Γ)‖ ≤ ‖X‖ := lp.norm_apply_le_norm (by norm_num) X _
  have h2 : ‖X‖ ≤ GR T c * ‖δe‖ := (∑ g : T, c g • leftReg (g : Γ)).le_opNorm δe
  rw [hX, hnorm, hδ, mul_one] at *
  linarith

lemma lin_of_close {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℂ)
    (h : ∀ c ∈ Sph T, |GG T ρ c - GR T c| ≤ 1 / 4) :
    LinearIndependent ℂ (fun g : T => ρ g) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  by_contra hg
  have hpos : 0 < ‖c‖ := lt_of_lt_of_le (norm_pos_iff.mpr hg) (norm_le_pi_norm c g)
  set c' : T → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c with hc'def
  have hc' : c' ∈ Sph T := by
    show ‖c'‖ = 1
    rw [hc'def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hpos.ne']
  have hzero : GG T ρ c' = 0 := by
    unfold GG
    have : ∑ g : T, c' g • ρ g = ((‖c‖⁻¹ : ℝ) : ℂ) • ∑ g : T, c g • ρ g := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [hc'def, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [this, hc, smul_zero]
    unfold opNorm
    simp
  have h1 := h c' hc'
  have h2 := GR_ge T c' hc'
  rw [hzero, zero_sub, abs_neg] at h1
  have h3 : GR T c' ≤ 1 / 4 := le_trans (le_abs_self _) h1
  linarith

lemma det_lin (m : ℕ → ℕ) (π : ∀ n, Γ →* Matrix.unitaryGroup (Fin (m n)) ℂ)
    (h : StronglyConverges (fun n g => (π n g).1)) :
    ∀ᶠ n in atTop, LinearIndependent ℂ (fun g : T => (π n g).1) := by
  obtain ⟨F, hFS, hF⟩ := approx (Sph T) (Sph_compact T) (T.card : ℝ) (Nat.cast_nonneg _) (1 / 8)
    (by norm_num)
  have hev : ∀ᶠ n in atTop, ∀ y ∈ F, |GG T (fun g => (π n g).1) y - GR T y| ≤ 1 / 8 := by
    rw [Filter.eventually_all_finset]
    intro y _
    have ht := h (zc T y)
    simp only [repOp_zc, regOp_zc] at ht
    have := Metric.tendsto_nhds.mp ht (1 / 8) (by norm_num)
    exact this.mono (fun n hn => by rw [Real.dist_eq] at hn; exact hn.le)
  refine hev.mono (fun n hn => lin_of_close T (fun g => (π n g).1) (fun c hc => ?_))
  have := hF _ _ (GG_lip T _ (fun g => (π n g).2)) (GR_lip T) hn c hc
  linarith

lemma prob_lin (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (m' : ℕ → ℕ) (π' : ∀ n, Ω n → Γ →* Matrix.unitaryGroup (Fin (m' n)) ℂ)
    (h : StronglyConvergesInProb P (fun n ω g => (π' n ω g).1)) :
    Tendsto (fun n => P n {ω | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}) atTop (𝓝 1) := by
  obtain ⟨F, hFS, hF⟩ := approx (Sph T) (Sph_compact T) (T.card : ℝ) (Nat.cast_nonneg _) (1 / 8)
    (by norm_num)
  have hsub : ∀ n, {ω : Ω n | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}ᶜ ⊆
      ⋃ y ∈ F, {ω | 1 / 8 < |GG T (fun g => (π' n ω g).1) y - GR T y|} := by
    intro n ω hω
    by_contra hc
    simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, not_lt] at hc
    apply hω
    refine lin_of_close T (fun g => (π' n ω g).1) (fun c hcS => ?_)
    have := hF _ _ (GG_lip T _ (fun g => (π' n ω g).2)) (GR_lip T) (fun y hy => hc y hy) c hcS
    linarith
  have hterm : ∀ y ∈ F, Tendsto (fun n => P n {ω : Ω n | 1 / 8 <
      |GG T (fun g => (π' n ω g).1) y - GR T y|}) atTop (𝓝 0) := by
    intro y _
    have := h (zc T y) (1 / 8) (by norm_num)
    simp only [repOp_zc, regOp_zc] at this
    exact this
  have hsum := tendsto_finset_sum F hterm
  rw [Finset.sum_const_zero] at hsum
  have hcomp : Tendsto (fun n => P n {ω : Ω n | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}ᶜ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le)
      (fun n => le_trans (measure_mono (hsub n)) (measure_biUnion_finset_le _ _))
  have hlow : Tendsto (fun n => 1 - P n {ω : Ω n | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}ᶜ)
      atTop (𝓝 1) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hcomp
      (Or.inl ENNReal.one_ne_top)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => prob_le_one)
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = P n Set.univ := measure_univ.symm
    _ = P n ({ω : Ω n | LinearIndependent ℂ (fun g : T => (π' n ω g).1)} ∪
          {ω : Ω n | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}ᶜ) := by
        rw [Set.union_compl_self]
    _ ≤ _ := measure_union_le _ _

end linind

end L61

open L61 in
/-- **Lemma 6.1** (uniform transfer and finite-set linear independence), arXiv:2609.18747v1,
pp. 21–22. Fix `K ≥ 2`, a discrete group `G` and `s_1, …, s_K ∈ G`; `Γ_n` and `Γ_∞` are the
quadratic radii (76), (77) of the tuple in `π_n` and in `λ_G`.
(i) If the unitary representations `π_n : G → U(m_n)` strongly converge to `λ_G`, then
`Γ_n → Γ_∞`; if the random unitary representations `π'_n(ω)` on probability spaces `(Ω_n, P_n)`
strongly converge in probability to `λ_G`, then `Γ_n → Γ_∞` in probability.
(ii) For every fixed finite set `T ⊂ G` of distinct elements, in the deterministic case
`(π_n(g))_{g ∈ T}` is linearly independent for all sufficiently large `n`; in the random case
`P_n[(π'_n(g))_{g ∈ T} is linearly independent] → 1`. Probabilities of events are outer measures. -/
theorem solution {Γ : Type*} [Group Γ] [DecidableEq Γ] (K : ℕ) (hK : 2 ≤ K) (s : Fin K → Γ)
    (m : ℕ → ℕ) (π : ∀ n, Γ →* Matrix.unitaryGroup (Fin (m n)) ℂ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (m' : ℕ → ℕ)
    (π' : ∀ n, Ω n → Γ →* Matrix.unitaryGroup (Fin (m' n)) ℂ) :
    (StronglyConverges (fun n g => (π n g).1) →
      Tendsto (fun n => gammaRep (fun g => (π n g).1) s) atTop (𝓝 (gammaReg s)) ∧
      ∀ T : Finset Γ, ∀ᶠ n in atTop, LinearIndependent ℂ (fun g : T => (π n g).1)) ∧
    (StronglyConvergesInProb P (fun n ω g => (π' n ω g).1) →
      (∀ δ : ℝ, 0 < δ → Tendsto
        (fun n => P n {ω | δ < |gammaRep (fun g => (π' n ω g).1) s - gammaReg s|}) atTop (𝓝 0)) ∧
      ∀ T : Finset Γ, Tendsto
        (fun n => P n {ω | LinearIndependent ℂ (fun g : T => (π' n ω g).1)}) atTop (𝓝 1)) := by
  refine ⟨fun h => ⟨det_gamma s m π h, fun T => det_lin T m π h⟩,
    fun h => ⟨fun δ hδ => prob_gamma s Ω P m' π' h δ hδ, fun T => prob_lin T Ω P m' π' h⟩⟩
