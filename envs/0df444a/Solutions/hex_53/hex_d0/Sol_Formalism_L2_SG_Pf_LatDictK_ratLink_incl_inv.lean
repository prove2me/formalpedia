-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDictK.ratLink_incl_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:27.57098+00:00
-- url     : https://prove2.me/submissions/92d1de0d-0697-410c-a590-9b0ce630394b

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_ea.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_KeyLemmaStatement
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Theorems.hex_74.hex_08.Thm_Formalism_L2_SG_Pf_LatDictK_fmatK_inv_mul
import Theorems.hex_bd.hex_c6.Thm_Formalism_L2_SG_Pf_LatDictK_ratLink_incl
import Theorems.hex_7f.hex_a0.Thm_Formalism_L2_SG_NormCut_ratLink_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open LatDictK
open Formalism.L2.SG.Pf.LatDictK
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.LatDictK
theorem _root_.solution {x : X.B.I.GA} {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (h : RatLink X x γ) (y : (VS D).V) :
    X.B.I.fmat x.2⁻¹ *ᵥ incl X.B.I (X.crd y) = incl X.B.I (X.crd (γ.symm y)) := by
  conv_lhs => rw [← γ.apply_symm_apply y, ← ratLink_incl X h]
  rw [mulVec_mulVec, fmatK_inv_mul, one_mulVec]
end Formalism.L2.SG.Pf.LatDictK
