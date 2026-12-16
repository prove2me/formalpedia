-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.smoothLift_compatibleOneForms_mk_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:30:27.461834+00:00
-- url     : https://prove2.me/submissions/9272d994-2e54-4019-a4eb-54e779228f59

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_d8.hex_46.Thm_GlobalTheory_PDForm_LiftRes_rel_bot
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6b.hex_05.Thm_GlobalTheory_PDForm_Inhab_rel_bot
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_5b.hex_95.Thm_P2M_GlobalTheory_UT_CoefField___inj_d46d00fd636b
import Theorems.hex_40.hex_2a.Thm_P2M_GlobalTheory_UT_CoefVal___inj_83bbc61b7480


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution (U : AffOp D.X) :
    Function.Injective (Submodule.Quotient.mk : Ω[(Λ.L.obj U).B⁄D.R] → K1 D.R (Λ.L.obj U).δ) := by
  intro x y h
  rw [Submodule.Quotient.eq] at h
  have h' : ι1 (x - y) ∈ rel D.R (Λ.L.obj U).δ := h
  rw [rel_bot, Ideal.mem_bot, map_sub, sub_eq_zero] at h'
  exact ExteriorAlgebra.ι_inj _ _ _ |>.1 h'
end GlobalTheory.PDForm.LiftRes
