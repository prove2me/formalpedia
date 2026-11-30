-- Prove2me | solution 1 for UpperTheory.V.Loc.sc_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:32.232472+00:00
-- url     : https://prove2.me/submissions/a1d63c30-a6a5-4cc5-9f63-218938bf85b8

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_f8.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SmoothComplA
import Theorems.hex_3e.hex_18.Thm_UpperTheory_V_Loc_sc_max
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_algHom_sub_constantCoeff_mem
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc
namespace UpperTheory.V.Loc
theorem _root_.solution (E : Type) [Field E] (n : ℕ) :
    Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) E)) = maximalIdeal _ := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun g hg => ?_
  · rintro _ ⟨i, rfl⟩
    exact (sc_max E n _).2 (by simp)
  · have := GlobalTheory.algHom_sub_constantCoeff_mem (AlgHom.id E (MvPowerSeries (Fin n) E))
      (K := Ideal.span (Set.range MvPowerSeries.X)) (fun j => Ideal.subset_span ⟨j, rfl⟩) g
    simpa [(sc_max E n g).1 hg] using this
end UpperTheory.V.Loc
