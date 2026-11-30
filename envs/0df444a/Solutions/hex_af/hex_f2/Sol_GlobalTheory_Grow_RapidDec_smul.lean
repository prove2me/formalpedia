-- Prove2me | solution 1 for GlobalTheory.Grow.RapidDec.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:56:56.472473+00:00
-- url     : https://prove2.me/submissions/1464fa64-6983-474e-9c1f-fc5e323a91be

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_b9.hex_d6.Thm_GlobalTheory_Grow_ModGrowth_of_bounded
import Theorems.hex_15.hex_e2.Thm_GlobalTheory_Grow_RapidDec_modGrowth_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
variable (V)
variable {V}
namespace GlobalTheory.Grow
namespace RapidDec
theorem _root_.solution {Φ : GA D V → ℂ} (c : ℂ) (h : RapidDec V Φ) : RapidDec V (c • Φ) :=
  h.modGrowth_mul (f := fun _ => c) (.of_bounded fun _ => le_rfl) (fun _ _ _ => rfl) continuous_const
end RapidDec
end GlobalTheory.Grow
