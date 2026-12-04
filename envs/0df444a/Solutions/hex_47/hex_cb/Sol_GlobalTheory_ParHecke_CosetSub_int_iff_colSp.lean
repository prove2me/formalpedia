-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSub.int_iff_colSp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:06:14.493914+00:00
-- url     : https://prove2.me/submissions/173189c0-f9c8-4b25-83e7-f3506d3961ac

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_23.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsKernelSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSub
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D D' : Type} [Fintype D] [DecidableEq D]
theorem solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset D) [Fintype D'] [DecidableEq D']
    (y : Matrix D' D 𝒪[k]) (κ : GL D 𝒪[k]) :
    (∀ i j, (inc y * (incG κ * torusElt k D ϖ (-indic s)).1) i j ∈ 𝒪[k]) ↔ colSp s κ ≤ LinearMap.ker (red y).mulVecLin := by
  classical
  have hI := Valuation.integer.integers (valuation k)
  have hD : ∀ (t : D → kˣ) (i j : D),
      ((diagT k D t : GL D k) : Matrix D D k) i j = if i = j then (t i : k) else 0 := by
    intro t i j
    simp only [diagT, leviEmb, leviTorus, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Matrix.blockDiagonal'_apply]
    by_cases h : i = j
    · subst h; simp [points, Matrix.GeneralLinearGroup.scalar]
    · have : ((points D).symm i).1 ≠ ((points D).symm j).1 := by simpa [points] using h
      simp [this, h]
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix D' D 𝒪[k], Q = y * κ.1 := ⟨_, rfl⟩
  have hL : ∀ i j, (inc y * (incG κ * torusElt k D ϖ (-indic s)).1) i j =
      (Q i j : k) * (((ϖ ^ (-indic s j)) : kˣ) : k) := by
    intro i j
    rw [Units.val_mul, ← Matrix.mul_assoc]
    have h1 : inc y * (incG κ).1 = inc Q := by
      simp only [inc, hQ]
      rw [Matrix.map_mul]
      rfl
    rw [h1, torusElt, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hD, if_pos rfl]; rfl
    · intro l _ hl; rw [hD, if_neg hl, mul_zero]
    · simp
  have hR : colSp s κ ≤ LinearMap.ker (red y).mulVecLin ↔
      ∀ i j, j ∈ s → IsLocalRing.residue 𝒪[k] (Q i j) = 0 := by
    rw [colSp, LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply',
      LinearEquiv.map_eq_zero_iff, ← Matrix.mul_assoc, red, red, ← Matrix.map_mul, projE, ← hQ]
    constructor
    · intro h i j hj
      have := congrFun (congrFun h i) j
      simpa [hj, Matrix.mul_diagonal] using this
    · intro h
      ext i j
      by_cases hj : j ∈ s
      · simp [hj, Matrix.mul_diagonal, h i j hj]
      · simp [hj, Matrix.mul_diagonal]
  rw [hR]
  simp only [hL]
  have hres : ∀ x : 𝒪[k], IsLocalRing.residue 𝒪[k] x = 0 ↔ valuation k (x : k) < 1 := by
    intro x
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx
      exact lt_of_le_of_ne (hI.map_le_one _) (fun h => hx (hI.isUnit_iff_valuation_eq_one.2 h))
    · intro hx hu
      have := hI.isUnit_iff_valuation_eq_one.1 hu
      change valuation k (x : k) = 1 at this
      rw [this] at hx; exact lt_irrefl _ hx
  have hvp : ∀ x : 𝒪[k], (x : k) * ((ϖ ^ (-1 : ℤ) : kˣ) : k) ∈ 𝒪[k] ↔ valuation k (x : k) < 1 := by
    intro x
    rw [Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one, (valuation k).mem_integer_iff, map_mul, map_inv₀, hϖ,
      mul_inv_le_iff₀ uniformizer_pos, one_mul, le_uniformizer_iff]
  constructor
  · intro h i j hj
    have := h i j
    simp only [indic, if_pos hj] at this
    exact (hres _).2 ((hvp _).1 this)
  · intro h i j
    by_cases hj : j ∈ s
    · simp only [indic, if_pos hj]
      exact (hvp _).2 ((hres _).1 (h i j hj))
    · simp only [indic, if_neg hj, neg_zero, zpow_zero, Units.val_one, mul_one]
      exact (Q i j).2
