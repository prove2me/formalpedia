-- Prove2me | solution 1 for IsotropicSpin.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-02T14:39:48.867819+00:00
-- url     : https://prove2.me/submissions/24b7eecf-c9da-4264-8e0a-819621d0b952

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Mathlib
import Definitions.hex_18.hex_e6.Def_WHAdditivity_Renyi_Model
import Definitions.hex_e5.hex_81.Def_IsotropicSpin_spinHalf
import Definitions.hex_79.hex_5e.Def_IsotropicSpin_spinOne
import Definitions.hex_d7.hex_07.Def_IsotropicSpin_isotropicChannel
import Definitions.hex_c9.hex_cb.Def_IsotropicSpin_densityOutputEntropies
import Definitions.hex_6a.hex_af.Def_IsotropicSpin_minEntropyOutput

open Matrix WHAdditivity.Renyi IsotropicSpin
open scoped ComplexOrder

theorem iso_ent_eq {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) :
    vonNeumannEntropy M = ∑ i, Real.negMulLog (hM.eigenvalues i) := by
  unfold vonNeumannEntropy
  rw [hM.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem (hM.eigenvectorUnitary).2, one_mul, trace_diagonal]
  simp

theorem iso_eig_sum {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : ∑ i, hM.eigenvalues i = (M.trace).re := by
  rw [hM.trace_eq_sum_eigenvalues]; simp

theorem iso_unit {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (i : n) :
    star ⇑(hM.eigenvectorBasis i) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hM.eigenvectorBasis.orthonormal.1 i]; simp

theorem iso_eig_le {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (c : ℝ) (h : ((c : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef) (i : n) :
    hM.eigenvalues i ≤ c := by
  rw [hM.eigenvalues_eq]
  have h1 := h.dotProduct_mulVec_nonneg (hM.eigenvectorBasis i)
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, iso_unit hM i] at h1
  have h2 := (Complex.nonneg_iff.1 h1).1
  simp at h2 ⊢
  linarith

theorem iso_eig_nonneg {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (h : M.PosSemidef) (i : n) : 0 ≤ hM.eigenvalues i := by
  rw [hM.eigenvalues_eq]
  have h1 := h.dotProduct_mulVec_nonneg (hM.eigenvectorBasis i)
  exact (Complex.nonneg_iff.1 h1).1

theorem iso_ent_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    vonNeumannEntropy (diagonal fun i => (d i : ℂ)) = ∑ i, Real.negMulLog (d i) := by
  have hM : (diagonal fun i => (d i : ℂ)).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext i; simp
  rw [iso_ent_eq hM]
  have hc := hM.charpoly_eq
  rw [charpoly_diagonal] at hc
  have hr := congrArg Polynomial.roots hc
  have e1 : ∀ g : n → ℂ, (Multiset.map (fun i => Polynomial.X - Polynomial.C (g i)) Finset.univ.val) =
      Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Multiset.map g Finset.univ.val) := by
    intro g; rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod, e1 (fun i => ((d i : ℝ) : ℂ)),
    e1 (fun i => (RCLike.ofReal (hM.eigenvalues i) : ℂ)), Polynomial.roots_multiset_prod_X_sub_C,
    Polynomial.roots_multiset_prod_X_sub_C] at hr
  have h3 := congrArg (Multiset.map fun z : ℂ => Real.negMulLog z.re) hr
  rw [Multiset.map_map, Multiset.map_map] at h3
  have h4 := congrArg Multiset.sum h3
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  convert h4.symm using 2 <;> congr 1

theorem iso_chord (a b x : ℝ) (ha : 0 ≤ a) (hab : a < b) (hx1 : a ≤ x) (hx2 : x ≤ b) :
    ((b - x) * Real.negMulLog a + (x - a) * Real.negMulLog b) / (b - a) ≤ Real.negMulLog x := by
  have hba : 0 < b - a := by linarith
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, show b - x + (x - a) = b - a by ring, div_self hba.ne']
  have h := Real.concaveOn_negMulLog.2 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from by simp; linarith)
    (show 0 ≤ (b - x) / (b - a) from div_nonneg (by linarith) hba.le)
    (show 0 ≤ (x - a) / (b - a) from div_nonneg (by linarith) hba.le) hsum
  simp only [smul_eq_mul] at h
  have hx : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp; ring
  rw [hx] at h
  calc ((b - x) * Real.negMulLog a + (x - a) * Real.negMulLog b) / (b - a)
      = (b - x) / (b - a) * Real.negMulLog a + (x - a) / (b - a) * Real.negMulLog b := by
        field_simp
    _ ≤ _ := h

theorem iso_half_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    isotropicChannel (1 / 2) spinHalf X = (1 / 3 : ℂ) • ((2 * X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X) := by
  ext i j
  simp only [isotropicChannel, spinHalf, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf

theorem iso_val_half : Real.negMulLog (1/3) + Real.negMulLog (2/3) = Real.log 3 - 2 / 3 * Real.log 2 := by
  simp only [Real.negMulLog]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

theorem iso_half_lower (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensity ρ) :
    Real.log 3 - 2 / 3 * Real.log 2 ≤ vonNeumannEntropy (isotropicChannel (1 / 2) spinHalf ρ) := by
  obtain ⟨hpsd, htr⟩ := hρ
  have hMe : isotropicChannel (1 / 2) spinHalf ρ = (1 / 3 : ℂ) • ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ρ) := by
    rw [iso_half_eq, htr, mul_one]
  have hH : (isotropicChannel (1 / 2) spinHalf ρ).IsHermitian := by
    rw [hMe]
    refine IsHermitian.ext fun i j => ?_
    have := congrFun (congrFun hpsd.1.eq i) j
    simp only [conjTranspose_apply] at this
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hup : ∀ i, hH.eigenvalues i ≤ 2 / 3 := by
    intro i
    apply iso_eig_le hH
    have : (((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - isotropicChannel (1 / 2) spinHalf ρ)
        = (1 / 3 : ℂ) • ρ := by
      rw [hMe]; ext i j; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
    rw [this]
    exact hpsd.smul (by rw [Complex.nonneg_iff]; norm_num)
  have hs : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have := iso_eig_sum hH
    rw [Fin.sum_univ_two] at this
    rw [this, hMe]
    simp [trace_smul, trace_sub, htr, Matrix.trace_one]
    norm_num
  rw [iso_ent_eq hH, Fin.sum_univ_two, ← iso_val_half]
  have h0 := iso_chord (1/3) (2/3) (hH.eigenvalues 0) (by norm_num) (by norm_num)
    (by linarith [hup 1]) (hup 0)
  have h1 := iso_chord (1/3) (2/3) (hH.eigenvalues 1) (by norm_num) (by norm_num)
    (by linarith [hup 0]) (hup 1)
  have : ((2/3 - hH.eigenvalues 0) * Real.negMulLog (1/3) + (hH.eigenvalues 0 - 1/3) * Real.negMulLog (2/3)) / (2/3 - 1/3) +
      ((2/3 - hH.eigenvalues 1) * Real.negMulLog (1/3) + (hH.eigenvalues 1 - 1/3) * Real.negMulLog (2/3)) / (2/3 - 1/3)
      = Real.negMulLog (1/3) + Real.negMulLog (2/3) := by
    have e1 : hH.eigenvalues 1 = 1 - hH.eigenvalues 0 := by linarith
    rw [e1]; field_simp; ring
  linarith

theorem iso_half_attain :
    vonNeumannEntropy (isotropicChannel (1 / 2) spinHalf (pureState ![1, 0])) =
      Real.log 3 - 2 / 3 * Real.log 2 := by
  have : isotropicChannel (1 / 2) spinHalf (pureState ![1, 0]) =
      diagonal (fun i => ((![1/3, 2/3] i : ℝ) : ℂ)) := by
    rw [iso_half_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pureState, vecMulVec, Matrix.trace, Fin.sum_univ_two] <;> norm_num
  rw [this, iso_ent_diag, Fin.sum_univ_two, ← iso_val_half]
  simp

theorem iso_half_pure_density : IsDensity (pureState (![1, 0] : Fin 2 → ℂ)) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  simp [pureState, vecMulVec, Matrix.trace, Fin.sum_univ_two]

theorem iso_half_unit : IsUnitVector (![1, 0] : Fin 2 → ℂ) := by
  simp [IsUnitVector, Fin.sum_univ_two]

theorem iso_sqrt2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

def isoJ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem iso_one_eq (X : Matrix (Fin 3) (Fin 3) ℂ) :
    isotropicChannel 1 spinOne X =
      (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) - isoJ * Xᵀ * isoJ) := by
  ext i j
  simp only [isotropicChannel, spinOne, Fin.sum_univ_three, isoJ]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring_nf <;> (try rw [iso_sqrt2]) <;> ring

theorem iso_spinOne_herm (k : Fin 3) : (spinOne k)ᴴ = spinOne k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [spinOne, conjTranspose_apply]

theorem iso_J_herm : isoJᴴ = isoJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [isoJ, conjTranspose_apply]

theorem iso_one_lower (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : IsDensity ρ) :
    Real.log 2 ≤ vonNeumannEntropy (isotropicChannel 1 spinOne ρ) := by
  obtain ⟨hpsd, htr⟩ := hρ
  have hP : (isotropicChannel 1 spinOne ρ).PosSemidef := by
    unfold isotropicChannel
    refine PosSemidef.smul ?_ (by rw [Complex.nonneg_iff]; norm_num)
    rw [Fin.sum_univ_three]
    have h : ∀ k, (spinOne k * ρ * spinOne k).PosSemidef := by
      intro k
      have := hpsd.conjTranspose_mul_mul_same (spinOne k)
      rwa [iso_spinOne_herm] at this
    exact ((h 0).add (h 1)).add (h 2)
  have hH := hP.1
  have hup : ∀ i, hH.eigenvalues i ≤ 1 / 2 := by
    intro i
    apply iso_eig_le hH
    have : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - isotropicChannel 1 spinOne ρ)
        = (1 / 2 : ℂ) • (isoJᴴ * ρᵀ * isoJ) := by
      rw [iso_one_eq, htr, iso_J_herm]; ext i j; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
    rw [this]
    exact (hpsd.transpose.conjTranspose_mul_mul_same isoJ).smul (by rw [Complex.nonneg_iff]; norm_num)
  have hlo : ∀ i, 0 ≤ hH.eigenvalues i := iso_eig_nonneg hH hP
  have hs : hH.eigenvalues 0 + hH.eigenvalues 1 + hH.eigenvalues 2 = 1 := by
    have := iso_eig_sum hH
    rw [Fin.sum_univ_three] at this
    rw [this, iso_one_eq]
    have ht := htr
    simp only [Matrix.trace, Fin.sum_univ_three] at ht ⊢
    simp [isoJ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]
    have := congrArg Complex.re ht
    simp at this
    linarith
  rw [iso_ent_eq hH, Fin.sum_univ_three]
  have hc : ∀ i, hH.eigenvalues i * Real.log 2 ≤ Real.negMulLog (hH.eigenvalues i) := by
    intro i
    have := iso_chord 0 (1/2) (hH.eigenvalues i) le_rfl (by norm_num) (hlo i) (hup i)
    have e : ((1/2 - hH.eigenvalues i) * Real.negMulLog 0 + (hH.eigenvalues i - 0) *
        Real.negMulLog (1/2)) / (1/2 - 0) = hH.eigenvalues i * Real.log 2 := by
      simp only [Real.negMulLog, one_div, Real.log_inv]; ring
    linarith
  have := hc 0; have := hc 1; have := hc 2
  have hl : (hH.eigenvalues 0 + hH.eigenvalues 1 + hH.eigenvalues 2) * Real.log 2 = Real.log 2 := by
    rw [hs, one_mul]
  linarith

theorem iso_one_attain :
    vonNeumannEntropy (isotropicChannel 1 spinOne (pureState ![1, 0, 0])) = Real.log 2 := by
  have : isotropicChannel 1 spinOne (pureState ![1, 0, 0]) =
      diagonal (fun i => ((![1/2, 1/2, 0] i : ℝ) : ℂ)) := by
    rw [iso_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pureState, vecMulVec, Matrix.trace, Fin.sum_univ_three, isoJ, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;> norm_num
  rw [this, iso_ent_diag, Fin.sum_univ_three]
  simp [Real.negMulLog, Real.log_inv]; ring

theorem iso_one_pure_density : IsDensity (pureState (![1, 0, 0] : Fin 3 → ℂ)) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  simp [pureState, vecMulVec, Matrix.trace, Fin.sum_univ_three]

theorem iso_one_unit : IsUnitVector (![1, 0, 0] : Fin 3 → ℂ) := by
  simp [IsUnitVector, Fin.sum_univ_three]

theorem iso_inf (S : Set ℝ) (v : ℝ) (hl : ∀ x ∈ S, v ≤ x) (hm : v ∈ S) :
    BddBelow S ∧ sInf S = v :=
  ⟨⟨v, hl⟩, IsLeast.csInf_eq ⟨hm, hl⟩⟩

theorem iso_pure_density {n : Type*} [Fintype n] (φ : n → ℂ) (h : IsUnitVector φ) :
    IsDensity (pureState φ) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  simp only [pureState, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    Complex.mul_conj]
  unfold IsUnitVector at h
  exact_mod_cast h

theorem solution :
    (BddBelow (densityOutputEntropies (isotropicChannel (1 / 2) spinHalf)) ∧
      minEntropyOutput (isotropicChannel (1 / 2) spinHalf) = Real.log 3 - 2 / 3 * Real.log 2 ∧
      BddBelow (WHAdditivity.Renyi.outputEntropies 1 (isotropicChannel (1 / 2) spinHalf)) ∧
      WHAdditivity.Renyi.minOutputEntropy 1 (isotropicChannel (1 / 2) spinHalf) =
        Real.log 3 - 2 / 3 * Real.log 2) ∧
    (BddBelow (densityOutputEntropies (isotropicChannel 1 spinOne)) ∧
      minEntropyOutput (isotropicChannel 1 spinOne) = Real.log 2 ∧
      BddBelow (WHAdditivity.Renyi.outputEntropies 1 (isotropicChannel 1 spinOne)) ∧
      WHAdditivity.Renyi.minOutputEntropy 1 (isotropicChannel 1 spinOne) = Real.log 2) := by
  have h1 := iso_inf (densityOutputEntropies (isotropicChannel (1 / 2) spinHalf))
    (Real.log 3 - 2 / 3 * Real.log 2)
    (by rintro x ⟨ρ, hρ, rfl⟩; exact iso_half_lower ρ hρ)
    ⟨_, iso_half_pure_density, iso_half_attain.symm⟩
  have h2 := iso_inf (WHAdditivity.Renyi.outputEntropies 1 (isotropicChannel (1 / 2) spinHalf))
    (Real.log 3 - 2 / 3 * Real.log 2)
    (by
      rintro x ⟨φ, hφ, rfl⟩
      simp only [renyiEntropy, if_true]
      exact iso_half_lower _ (iso_pure_density φ hφ))
    ⟨_, iso_half_unit, by simp only [renyiEntropy, if_true]; exact iso_half_attain.symm⟩
  have h3 := iso_inf (densityOutputEntropies (isotropicChannel 1 spinOne)) (Real.log 2)
    (by rintro x ⟨ρ, hρ, rfl⟩; exact iso_one_lower ρ hρ)
    ⟨_, iso_one_pure_density, iso_one_attain.symm⟩
  have h4 := iso_inf (WHAdditivity.Renyi.outputEntropies 1 (isotropicChannel 1 spinOne))
    (Real.log 2)
    (by
      rintro x ⟨φ, hφ, rfl⟩
      simp only [renyiEntropy, if_true]
      exact iso_one_lower _ (iso_pure_density φ hφ))
    ⟨_, iso_one_unit, by simp only [renyiEntropy, if_true]; exact iso_one_attain.symm⟩
  exact ⟨⟨h1.1, h1.2, h2.1, h2.2⟩, ⟨h3.1, h3.2, h4.1, h4.2⟩⟩
