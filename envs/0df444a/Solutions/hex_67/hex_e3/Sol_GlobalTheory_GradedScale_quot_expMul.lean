-- Prove2me | solution 1 for GlobalTheory.GradedScale.quot_expMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:33:37.106056+00:00
-- url     : https://prove2.me/submissions/5aa77a38-298e-494f-81f4-6e31cdaf08d5

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalQuadraticRelations
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_a7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineMetricUnderScaling
import Theorems.hex_a0.hex_98.Thm_GlobalTheory_GradedScale_quotGram_smul
import Theorems.hex_07.hex_24.Thm_GlobalTheory_GradedScale_gram_expMul
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_74.hex_0c.Thm_GlobalTheory_HermFrame_posDef_subGram
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_66.hex_89.Thm_GlobalTheory_Met_ext_of_exists
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.GradedScale
open GlobalTheory.HermFrame
open scoped ComplexOrder
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.GradedScale
theorem _root_.solution {S : ShortComplex X.Modules} {r s : ℕ} (h : Met p σ S.X₂ (r + s))
    (u : CxPts p σ → ℝ) (hS : S.ShortExact) (h₁ : VB.IsVB S.X₁ r) (h₃ : VB.IsVB S.X₃ s) :
    (h.expMul u).quot hS h₁ h₃ = (h.quot hS h₁ h₃).expMul u :=
  Met.ext_of_exists fun y => by
    obtain ⟨a, hy⟩ := Met.exists_adapted hS h₁ h₃ y
    refine ⟨a.quot, hy, ?_⟩
    rw [Met.quot_G _ hS h₁ h₃ a hy, gram_expMul, quotGram_smul (by exact_mod_cast (Real.exp_pos _).ne')
      (posDef_subGram (h.posDef_gram_frame hS a hy)).det_pos.ne'.isUnit, ← h.quot_G hS h₁ h₃ a hy]
    rfl
end GlobalTheory.GradedScale
