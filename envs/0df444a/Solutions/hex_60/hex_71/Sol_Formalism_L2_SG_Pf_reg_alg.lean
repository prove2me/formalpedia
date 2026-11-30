-- Prove2me | solution 1 for Formalism.L2.SG.Pf.reg_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:00:39.21363+00:00
-- url     : https://prove2.me/submissions/4469deb4-0b75-4e8d-9fa2-0382aa4cb0ac

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_b1.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrExistsMeasRep
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_e9.hex_0c.Def_Lemmata_GeneralBFactRightLast_Slot
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_e6.Thm_Formalism_MainNotions_LeviCoordinates_rr_mul
import Theorems.hex_ba.hex_6e.Thm_Formalism_MainNotions_LeviCoordinates_rr_norm
import Theorems.hex_2c.hex_1b.Thm_Formalism_MainNotions_LeviCoordinates_rr_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows Formalism.L2.SG.RowsDef
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hU : UnimodGf) (I : AutInst) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure]
    (fund : Set I.GA) (hfund : I.IsFundDom (I.muA μf) fund)
    (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)) (hR : I.IsRightReg μf fund R) :
    (∀ a b, R (a * b) = (R a).comp (R b)) ∧ R 1 = 1 ∧ ∀ a F, ‖R a F‖ = ‖F‖ := by
  have : μf.IsMulRightInvariant := hU I μf
  have : (I.muA μf).IsMulLeftInvariant := Measure.prod.instIsMulLeftInvariant
  have : (I.muA μf).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  have h1 : Formalism.MainNotions.LeviCoordinates.rr_FD (I.muA μf) (Formalism.MainNotions.LeviCoordinates.rr_GF I) fund := ⟨hfund.1, hfund.2.1, hfund.2.2⟩
  have h2 : Formalism.MainNotions.LeviCoordinates.rr_IsReg (I.muA μf) (Formalism.MainNotions.LeviCoordinates.rr_GF I) fund R := hR
  exact ⟨fun a b => Formalism.MainNotions.LeviCoordinates.rr_mul h1 h2 a b, Formalism.MainNotions.LeviCoordinates.rr_one h1 h2,
    fun a F => Formalism.MainNotions.LeviCoordinates.rr_norm h1 h2 a F⟩
end Formalism.L2.SG.Pf
