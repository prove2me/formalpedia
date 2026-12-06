-- Prove2me | solution 1 for GlobalTheory.CurvePID.finite_not_isPrincipalIdealRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:09.566459+00:00
-- url     : https://prove2.me/submissions/9369fb03-0a0f-476e-99a0-1fb42394cd51

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveSingularPointsFinite
import Theorems.hex_f0.hex_ba.Thm_GlobalTheory_CurvePID_coheight_le_one
import Theorems.hex_96.hex_8b.Thm_GlobalTheory_CurvePID_finite_of_isClosed
import Theorems.hex_7e.hex_7a.Thm_GlobalTheory_CurvePID_isIntegrallyClosed_stalk
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_Retract_isProper
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_77.hex_98.Thm_GlobalTheory_VB_IsProjCurve_isProperCurve
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.CurvePID
namespace GlobalTheory.CurvePID
theorem _root_.solution : ∀ (κ : Type) [Field κ] [CharZero κ] (C : Scheme.{0}) [Algebra κ Γ(C, ⊤)] [IsIntegral C], IsProjCurve κ C → {x : C | ¬ IsPrincipalIdealRing (C.presheaf.stalk x)}.Finite := by
  intro κ _ _ C _ _ hC
  have := hC.isNoetherian
  have := hC.isProperCurve.isProper
  let f : C ⟶ Spec (.of κ) := strHom κ C
  have : IsProper f := this
  have : LocallyOfFinitePresentation f := inferInstance
  have hη : genericPoint C ∈ f.smoothLocus := f.genericPoint_mem_smoothLocus_of_perfectField
  refine (finite_of_isClosed hC.dim_eq f.smoothLocus.2.isClosed_compl fun h => h hη).subset
    fun x hx hU => hx ?_
  have hn := isIntegrallyClosed_stalk f hU
  have h1 : Ring.KrullDimLE 1 (C.presheaf.stalk x) :=
    krullDimLE_of_coheight_le (coheight_le_one hC.dim_eq x)
  have h3 : IsIntegrallyClosed (C.presheaf.stalk x) ∧ ∀ P : Ideal (C.presheaf.stalk x),
      P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal _ :=
    ⟨hn, fun P h0 hP => IsLocalRing.eq_maximalIdeal
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h1 P h0 hP)⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (C.presheaf.stalk x)).out 0 3).mpr h3
end GlobalTheory.CurvePID
