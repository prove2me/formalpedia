-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.subE_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:05:02.136348+00:00
-- url     : https://prove2.me/submissions/2de4b258-74bc-4a96-88a2-9ad961c86322

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_45.hex_fb.Thm_GlobalTheory_Mem_R3_DefLatBC_range_baseChange
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_Mem_R3_DefLatBC_map_injective
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K'] [StarRing K] [StarRing K']
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (φ : K →+* K') {n n' : ℕ} (C : Matrix (Fin n') (Fin n) K') (hC : Function.Injective C.mulVec)
    (W : Submodule K (Fin n → K)) (W' : Submodule K' (Fin n' → K'))
    (hW : W' = Submodule.span K' ((fun x : Fin n → K => C *ᵥ (fun k => φ (x k))) '' (W : Set (Fin n → K)))) :
    ∃ A : Matrix (Fin (subDim W')) (Fin (subDim W)) K', Function.Bijective A.mulVec ∧
      subE W' * A = C * (subE W).map φ := by
  obtain ⟨hi, hr⟩ := subspace_image_spec K n W
  obtain ⟨hi', hr'⟩ := subspace_image_spec K' n' W'
  have hrange : LinearMap.range (C * (subE W).map φ).mulVecLin = W' := by
    have := range_baseChange φ (1 : Matrix (Fin (subDim W)) (Fin (subDim W)) K') (fun x => ⟨x, Matrix.one_mulVec x⟩)
      C (subE W) (C * (subE W).map φ) (Matrix.mul_one _)
    rw [this, hr, hW]
  have hcol : ∀ j, ∃ y, (subE W') *ᵥ y = (C * (subE W).map φ) *ᵥ (Pi.single j 1) := fun j => by
    have : (C * (subE W).map φ) *ᵥ (Pi.single j 1) ∈ LinearMap.range (subE W').mulVecLin := by
      rw [hr', ← hrange]; exact ⟨_, rfl⟩
    exact this
  choose y hy using hcol
  have hA : subE W' * (Matrix.of fun i j => y j i) = C * (subE W).map φ := by
    ext i j
    have := congrFun (hy j) i
    rw [Matrix.mulVec_single_one] at this
    exact this
  refine ⟨Matrix.of fun i j => y j i, ⟨?_, ?_⟩, hA⟩
  · intro x x' h
    have := congrArg (subE W').mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
    exact map_injective φ _ hi (hC this)
  · intro z
    have : (subE W') *ᵥ z ∈ LinearMap.range (C * (subE W).map φ).mulVecLin := by
      rw [hrange.trans hr'.symm]; exact ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := this
    refine ⟨x, hi' ?_⟩
    rw [Matrix.mulVec_mulVec, hA]
    exact hx
end GlobalTheory.Mem.R3.DefLatBC
