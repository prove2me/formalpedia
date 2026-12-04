-- Prove2me | solution 1 for GlobalTheory.HeckeValues.rig_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:17.535632+00:00
-- url     : https://prove2.me/submissions/251ee609-cf1a-4594-9cbb-dc0f57fe24a2

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_62.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyLiftsToLatticeMapScalingForms
import Definitions.hex_be.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeThetaTraceValuesAtComplexPoints
import Theorems.hex_05.hex_44.Thm_GlobalTheory_HeckeValues_pullbackGenerator_chart_transition
import Theorems.hex_67.hex_34.Thm_GlobalTheory_HeckeValues_rig_ev
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_MoveValues_ev_gm
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
open GlobalTheory.HkFam (admitted)
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.MoveValues
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeValues
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x x' : Sp ℂ ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {p : ℕ}
  {β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))} {β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2))}
namespace GlobalTheory.HeckeValues
theorem _root_.solution (y : Sp ℂ ⟶ S) {i i' : L.L.ι} (h : (y ≫ eSec A) cpt ∈ L.L.U i) (h' : (y ≫ eSec A) cpt ∈ L.L.U i') :
    valAt' y ((L.L.pull (eSec A)).U (fun _ => i)) (L.rig.s (fun _ => i)).val =
      valAt' (y ≫ eSec A) (L.L.U i ⊓ L.L.U i') (L.L.g i i').val *
        valAt' y ((L.L.pull (eSec A)).U (fun _ => i')) (L.rig.s (fun _ => i')).val := by
  rw [← rig_ev y i h, ← rig_ev y i' h', ← ev_gm (y ≫ eSec A) (L.L.U i ⊓ L.L.U i') ⟨h, h'⟩, ← map_mul,
    ← Units.val_mul, pullbackGenerator_chart_transition L.rigGen y cpt h h']
end GlobalTheory.HeckeValues
