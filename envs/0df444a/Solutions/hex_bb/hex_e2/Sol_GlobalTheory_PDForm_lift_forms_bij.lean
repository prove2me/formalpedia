-- Prove2me | solution 1 for GlobalTheory.PDForm.lift_forms_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:19.814771+00:00
-- url     : https://prove2.me/submissions/6d5fc9f1-a20e-453c-afa2-c62d7d4d9b1b

import Mathlib
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsBijectiveDegreeOneTwo
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_17.hex_e6.Thm_GlobalTheory_PDForm_LiftRes_fm_bij
import Theorems.hex_88.hex_46.Thm_GlobalTheory_PDForm_LiftRes_liftOneFormsToCompatible_bijective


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
open GlobalTheory GlobalTheory.PDForm
namespace GlobalTheory.PDForm
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D) (U : AffOp D.X),
    Function.Bijective (fun ω : Ω[Sec D.s U.unop.1⁄D.R] ↦
      (Submodule.Quotient.mk ((Λ.semi U).m1 ω) : K1 D.R (Λ.L.obj U).δ)) ∧
    Function.Bijective (fun x : Om D.R (Sec D.s U.unop.1) 2 ↦
      (Submodule.Quotient.mk ((Λ.semi U).mOm 2 x) : K D.R (Λ.L.obj U).δ 2)) :=
  fun _ Λ U ↦ ⟨LiftRes.liftOneFormsToCompatible_bijective Λ U, LiftRes.fm_bij Λ U 2⟩
end GlobalTheory.PDForm
