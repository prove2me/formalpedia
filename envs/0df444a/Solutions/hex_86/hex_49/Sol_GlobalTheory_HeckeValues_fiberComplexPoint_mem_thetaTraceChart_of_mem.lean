-- Prove2me | solution 1 for GlobalTheory.HeckeValues.fiberComplexPoint_mem_thetaTraceChart_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:19:25.892075+00:00
-- url     : https://prove2.me/submissions/31a64c68-6d59-483d-90ff-f11a3d1b61e1

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_62.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyLiftsToLatticeMapScalingForms
import Definitions.hex_be.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeThetaTraceValuesAtComplexPoints
import Theorems.hex_36.hex_19.Thm_GlobalTheory_HeckeValues_mem_twoPullbackChart_iff
import Theorems.hex_26.hex_f4.Thm_GlobalTheory_HeckeValues_rpt_snd
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_HeckeValues_rpt_mulT
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] (L : RigLB A) {x x' : Sp ℂ ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {p : ℕ}
  (β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))) (β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2)))
variable {L β β₀}
namespace GlobalTheory.HeckeValues
theorem _root_.solution (a : Over.mk x ⟶ A) {k j : L.L.ι} (hk : pl a cpt ∈ L.L.U k) (hj : pl (a ^ p) cpt ∈ L.L.U j) :
    rpt a cpt ∈ LB.wchart L.L (isoφ A (mulT A (Over.mk x) p).left) ![k, j] := by
  refine (mem_twoPullbackChart_iff _ _ _ _).2 ⟨?_, ?_⟩
  · show (rpt a ≫ (snd (Over.mk x) A).left) cpt ∈ _
    rw [rpt_snd]; exact hk
  · show (rpt a ≫ (mulT A (Over.mk x) p).left ≫ (snd (Over.mk x) A).left) cpt ∈ _
    rw [← Category.assoc, rpt_mulT, rpt_snd]; exact hj
end GlobalTheory.HeckeValues
