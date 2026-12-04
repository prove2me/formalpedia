-- Prove2me | solution 1 for PositivityTheory.DM.dixmierMalliavinFactorisation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:06:33.57321+00:00
-- url     : https://prove2.me/submissions/2c6eea38-6448-4507-a2ec-8d695d618b2c

import Definitions.hex_09.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DixmierMalliavin_DecompDirection
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_65.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlueSmoothOfCompactSupportStatement
import Definitions.hex_2d.hex_c2.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DixmierMalliavin_DixmierMalliavinFactorisationHolds
import Theorems.hex_65.hex_05.Thm_PositivityTheory_DM_factor_abs
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_23.hex_dc.Thm_GlobalTheory_Orb_ccSmooth_le
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open GlobalTheory.Orb
namespace PositivityTheory.DM
theorem _root_.solution : GlobalTheory.Published.DixmierMalliavinFactorisation := by
  intro G _ _ _ _ _ n _ _ ι hι μ _ V hV f hf
  letI := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  letI := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := n) (α := ℂ)
  haveI : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
  let T : (n → n → ℂ) ≃L[ℝ] Matrix n n ℂ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have e : CcMat ι = CcSmooth fun g => ι g :=
    le_antisymm (ccSmooth_le (p := T.symm) T.symm.contDiff fun _ => rfl) (ccSmooth_le (p := T) T.contDiff fun _ => rfl)
  rw [e] at hf ⊢
  exact PositivityTheory.DM.factor_abs ι hι μ hV hf
end PositivityTheory.DM
