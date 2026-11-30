-- Prove2me | solution 1 for GlobalTheory.finitePlaceBound_inv_rootOfUnity_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:23:58.461558+00:00
-- url     : https://prove2.me/submissions/557912e6-7e87-418d-b6b2-1bf1b1ef1ee6

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatLatSmulLeOfIsIntegral
import Theorems.hex_dd.hex_78.Thm_GlobalTheory_isIntegral_inv_of_pow_eq_one
import Theorems.hex_cc.hex_6f.Thm_GlobalTheory_matLat_smul_le_of_isIntegral
import Theorems.hex_fa.hex_23.Thm_Formalism_L2_Indef_Tree_localization_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
    {Df : DefSide Bs} (O : FunData K Df) (ze : Bs.Tup → K) (μ : Formalism.PairingDivisionLocalBalance.Pl K → Bs.Tup) (C b : ℝ)
    (hze : ∀ t, ∃ n : ℕ, 0 < n ∧ ze t ^ n = 1) (h : LeafFP O μ C b) :
    LeafFP { O with vmu := fun t => (ze t)⁻¹ • O.vmu t } μ C b := by
  obtain ⟨ha, hb, hc⟩ := h
  refine ⟨fun w => ?_, hb, hc⟩
  obtain ⟨n, hn, hu⟩ := hze (μ w)
  exact le_trans (localization_mono _
    (matLat_smul_le_of_isIntegral _ (isIntegral_inv_of_pow_eq_one hn hu) _ _)) (ha w)
end GlobalTheory
