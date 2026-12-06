-- Prove2me | solution 1 for GlobalTheory.CxLine.degOfRank_pullback_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:04:32.481169+00:00
-- url     : https://prove2.me/submissions/693f5e5c-86c7-4f68-92d0-1a24b2edef2e

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegOfRankPullbackIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_60.hex_0d.Thm_GlobalTheory_chi_pushforward_of_isClosedImmersion
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option autoImplicit false
noncomputable section
open scoped GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.CxLine
variable {X Y : Scheme.{0}} (e : Y ≅ X)
variable {k : Type} [Field k] [Algebra k Γ(X, ⊤)] [Algebra k Γ(Y, ⊤)]
namespace GlobalTheory.CxLine
theorem _root_.solution
    (hf : ∀ r : k, e.hom.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r)
    (G : X.Modules) (r : ℕ) :
    degOfRank k ((Scheme.Modules.pullback e.hom).obj G) r = degOfRank k G r := by
  have h₁ : chi k G = chi k ((Scheme.Modules.pullback e.hom).obj G) :=
    (chi_congr k (pushPullIso e G)).trans (chi_pushforward_of_isClosedImmersion hf _)
  have h₂ : chi k (structureModule X) = chi k (structureModule Y) :=
    (chi_congr k (asIso (unitToPush e.hom))).trans (chi_pushforward_of_isClosedImmersion hf _)
  rw [degOfRank, degOfRank, h₁, h₂]
end GlobalTheory.CxLine
