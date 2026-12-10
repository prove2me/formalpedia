-- Prove2me | solution 1 for TargetedClosure.Stability.reduced_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T05:59:20.517674+00:00
-- url     : https://prove2.me/submissions/5b309649-980f-4ec6-b723-4f11dab3ccc2

import Mathlib
import Definitions.hex_bc.hex_a3.Def_TargetedClosure_Stability_Model

open Matrix
open TargetedClosure.Stability

private theorem p2m_spectrum_of_zero_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : ι → Prop) [DecidablePred p]
    (hA : ∀ i, ¬p i → ∀ j, A i j = 0) (z : ℂ) (hz : z ≠ 0) :
    z ∈ spectrum ℂ A ↔ z ∈ spectrum ℂ (A.toSquareBlockProp p) := by
  let B : Matrix ι ι ℂ := z • (1 : Matrix ι ι ℂ) - A
  have hp (i j : ι) : B i j = z * (1 : Matrix ι ι ℂ) i j - A i j := rfl
  have hB₂₁ (i : ι) (hi : ¬p i) (j : ι) (hj : p j) : B i j = 0 := by
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    rw [hp, hA i hi j, Matrix.one_apply_ne hij, mul_zero, sub_zero]
  have hB₁₁ : B.toSquareBlockProp p =
      z • (1 : Matrix {i // p i} {i // p i} ℂ) - A.toSquareBlockProp p := by
    ext i j
    change B i j = z * (1 : Matrix {i // p i} {i // p i} ℂ) i j - A i j
    rw [hp]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  have hB₂₂ : B.toSquareBlockProp (fun i => ¬p i) =
      z • (1 : Matrix {i // ¬p i} {i // ¬p i} ℂ) := by
    ext i j
    change B i j = z * (1 : Matrix {i // ¬p i} {i // ¬p i} ℂ) i j
    rw [hp, hA i i.2, sub_zero]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ← hB₁₁]
  change ¬IsUnit B ↔ ¬IsUnit (B.toSquareBlockProp p)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.twoBlockTriangular_det B p hB₂₁, hB₂₂, Matrix.det_smul, Matrix.det_one, mul_one]
  simp only [isUnit_iff_ne_zero, not_not, mul_eq_zero, pow_eq_zero_iff', hz, false_and, or_false]

-- Inverse identity adapted from Prove2Me accepted submission
-- 61386fe0-dca6-4859-b04e-0e88ce2cba14 for TargetedClosure.Stability.Vinv_eq.
private theorem p2m_Vinv_eq {n : ℕ} (P : Params n) (hP : P.Standing) :
    (Vmat P)⁻¹ = Vinv P := by
  obtain ⟨_, _, _, _, hκ, hγ, hμ, _, _, _, _, _⟩ := hP
  have ha : 0 < P.μ + P.κ := add_pos hμ hκ
  have hb : 0 < P.μ + P.γ := add_pos hμ hγ
  have collapse (a b c : Fin 3) (i j : Fin n) :
      (∑ k : Fin n, Vmat P (a, i) (c, k) * Vinv P (c, k) (b, j)) =
        if i = j then Vmat P (a, i) (c, i) * Vinv P (c, i) (b, i) else 0 := by
    rw [Finset.sum_eq_single i]
    · split_ifs with h
      · subst j
        rfl
      · simp [Vinv, h]
    · intro k _ hk
      simp [Vmat, Ne.symm hk]
    · simp
  have hmul : Vmat P * Vinv P = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [collapse]
    by_cases hij : i = j
    · subst j
      fin_cases a <;> fin_cases b <;>
        simp (config := { decide := true }) [Vmat, Vinv, Fin.sum_univ_three] <;>
        field_simp [ha.ne', hb.ne'] <;> ring
    · simp [hij, Prod.mk.injEq]
  exact Matrix.inv_eq_right_inv hmul

private theorem p2m_matrix_seven {n : ℕ} (P : Params n) (hP : P.Standing)
    (x : Fin n → ℝ) (hx : IsActivity x) :
    (spectrum ℂ ((Fmat P x * (Vmat P)⁻¹).map (algebraMap ℝ ℂ)) \ {0}) =
      (spectrum ℂ (((((P.ρ + P.α * (1 - P.ρ)) * P.β * P.κ /
        ((P.μ + P.κ) * (P.μ + P.γ))) • Fbar P x).map (algebraMap ℝ ℂ))) \ {0}) := by
  classical
  rw [p2m_Vinv_eq P hP]
  let c := (P.ρ + P.α * (1 - P.ρ)) * P.β * P.κ / ((P.μ + P.κ) * (P.μ + P.γ))
  let A := (Fmat P x * Vinv P).map (algebraMap ℝ ℂ)
  let p : Idx n → Prop := fun i => i.1 = 0
  let e : {i : Idx n // p i} ≃ Fin n :=
    { toFun := fun i => i.1.2
      invFun := fun i => ⟨(0,i), rfl⟩
      left_inv := by
        rintro ⟨⟨a,i⟩,h⟩
        change a = 0 at h
        subst a
        rfl
      right_inv := by intro i; rfl }
  have hzero (i : Idx n) (hi : ¬p i) (j : Idx n) : A i j = 0 := by
    change (algebraMap ℝ ℂ) ((Fmat P x * Vinv P) i j) = 0
    change i.1 ≠ 0 at hi
    simp [Matrix.mul_apply, Fmat, hi]
  have hentry (i j : Fin n) : (Fmat P x * Vinv P) (0,i) (0,j) = c * Fbar P x i j := by
    have hcollapse (a : Fin 3) :
        (∑ k : Fin n, Fmat P x (0,i) (a,k) * Vinv P (a,k) (0,j)) =
        Fmat P x (0,i) (a,j) * Vinv P (a,j) (0,j) := by
      rw [Finset.sum_eq_single j]
      · intro b _ hb
        simp [Vinv, hb]
      · simp
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hcollapse, Fin.sum_univ_three]
    simp (config := {decide := true}) [Fmat, Vinv, Fbar, c]
    ring
  have hblock : Matrix.reindexAlgEquiv ℂ ℂ e (A.toSquareBlockProp p) =
      (c • Fbar P x).map (algebraMap ℝ ℂ) := by
    ext i j
    change (algebraMap ℝ ℂ) ((Fmat P x * Vinv P) (0,i) (0,j)) =
      (algebraMap ℝ ℂ) (c * Fbar P x i j)
    rw [hentry]
  have hspec := AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e) (A.toSquareBlockProp p)
  rw [hblock] at hspec
  change spectrum ℂ A \ {0} = spectrum ℂ ((c • Fbar P x).map (algebraMap ℝ ℂ)) \ {0}
  rw [hspec]
  ext z
  by_cases h : z = 0
  · simp [h]
  · simpa only [Set.mem_sdiff, Set.mem_singleton_iff, h, not_false_eq_true, and_true] using
      p2m_spectrum_of_zero_rows A p hzero z h


open scoped ENNReal Pointwise

private theorem p2m_normSup_remove_zero (s : Set ℂ) :
    (⨆ z ∈ s, (‖z‖₊ : ℝ≥0∞)) = ⨆ z ∈ s \ {0}, (‖z‖₊ : ℝ≥0∞) := by
  apply le_antisymm
  · refine iSup₂_le (fun z hz => ?_)
    by_cases h0 : z = 0
    · rw [h0, nnnorm_zero, ENNReal.coe_zero]
      exact zero_le
    · have hz' : z ∈ s \ {0} := ⟨hz, by simpa only [Set.mem_singleton_iff] using h0⟩
      exact le_iSup₂ (f := fun w (_ : w ∈ s \ {0}) => (‖w‖₊ : ℝ≥0∞)) z hz'
  · refine iSup₂_le (fun z hz => ?_)
    exact le_iSup₂ (f := fun w (_ : w ∈ s) => (‖w‖₊ : ℝ≥0∞)) z hz.1

private theorem p2m_radius_sdiff_zero_eq {A B : Type*} [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] (a : A) (b : B)
    (h : spectrum ℂ a \ {0} = spectrum ℂ b \ {0}) :
    spectralRadius ℂ a = spectralRadius ℂ b := by
  unfold spectralRadius
  rw [p2m_normSup_remove_zero (spectrum ℂ a), p2m_normSup_remove_zero (spectrum ℂ b), h]

private theorem p2m_radius_smul_pos {A : Type*} [Ring A] [Algebra ℂ A]
    (a : A) (c : ℝ) (hc : 0 < c) :
    spectralRadius ℂ ((c : ℂ) • a) = ENNReal.ofReal c * spectralRadius ℂ a := by
  let u : ℂˣ := Units.mk0 (c : ℂ) (by exact_mod_cast hc.ne')
  have hs : spectrum ℂ ((c : ℂ) • a) = (c : ℂ) • spectrum ℂ a :=
    spectrum.unit_smul_eq_smul a u
  have hnorm (z : ℂ) : (‖(c : ℂ) * z‖₊ : ℝ≥0∞) = ENNReal.ofReal c * ‖z‖₊ := by
    rw [nnnorm_mul, ENNReal.coe_mul]
    congr 1
    rw [Complex.nnnorm_real, ENNReal.ofReal_eq_coe_nnreal hc.le]
    congr 1
    exact NNReal.eq (Real.norm_of_nonneg hc.le)
  simp only [spectralRadius, hs, ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup₂_le
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    change (‖(c : ℂ) * w‖₊ : ℝ≥0∞) ≤ _
    rw [hnorm]
    exact le_iSup₂_of_le w hw le_rfl
  · apply iSup₂_le
    intro w hw
    rw [← hnorm]
    have hcw : (c : ℂ) * w ∈ (c : ℂ) • spectrum ℂ a :=
      Set.mem_smul_set.mpr ⟨w, hw, rfl⟩
    exact le_iSup₂ (f := fun z (_ : z ∈ (c : ℂ) • spectrum ℂ a) =>
      (‖z‖₊ : ℝ≥0∞)) ((c : ℂ) * w) hcw

theorem solution {n : ℕ} (P : Params n) (hP : P.Standing)
    (x : Fin n → ℝ) (hx : IsActivity x) :
    Re P x < 1 ↔ lam1 (Fbar P x) < ENNReal.ofReal (thr P) := by
  let c := (P.ρ + P.α * (1 - P.ρ)) * P.β * P.κ / ((P.μ + P.κ) * (P.μ + P.γ))
  have hPcopy := hP
  obtain ⟨_, _, _, hβ, hκ, hγ, hμ, _, _, _, _, hθ⟩ := hPcopy
  have hn : 0 < (P.ρ + P.α * (1 - P.ρ)) * P.β * P.κ := by positivity
  have hd : 0 < (P.μ + P.κ) * (P.μ + P.γ) := by positivity
  have hc : 0 < c := div_pos hn hd
  have hct : c * thr P = 1 := by
    dsimp [c, thr]
    field_simp
  have hmul : ENNReal.ofReal c * ENNReal.ofReal (thr P) = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, hct, ENNReal.ofReal_one]
  have hmap : ((c • Fbar P x).map (algebraMap ℝ ℂ)) =
      (c : ℂ) • ((Fbar P x).map (algebraMap ℝ ℂ)) := by
    ext i j
    change ((c * Fbar P x i j : ℝ) : ℂ) = (c : ℂ) * (Fbar P x i j : ℂ)
    push_cast
    rfl
  have heq : Re P x = ENNReal.ofReal c * lam1 (Fbar P x) := by
    unfold Re lam1
    rw [p2m_radius_sdiff_zero_eq _ _ (p2m_matrix_seven P hP x hx), hmap,
      p2m_radius_smul_pos _ c hc]
  rw [heq, ← hmul]
  exact (ENNReal.mul_right_strictMono (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).lt_iff_lt
