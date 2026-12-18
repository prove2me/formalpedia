-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.exists_fan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:39:44.236375+00:00
-- url     : https://prove2.me/submissions/0ae2e9ba-951e-48df-a33a-e38a8abb1efa

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_34.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedralStatement
import Definitions.hex_35.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPolyhedralCoverBalancedFormsCMFieldStatement
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCmStatement
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothProjectiveRefinementPolyFanStatement
import Definitions.hex_d0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransferStatement
import Definitions.hex_1f.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFan
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_a6.hex_7c.Thm_GlobalTheory_PolFan_baseFun_twist
import Theorems.hex_8c.hex_d2.Thm_GlobalTheory_T_dominatesLinearFormsOnBalancedForms_cm
import Theorems.hex_9b.hex_0b.Thm_GlobalTheory_T_exists_homogeneous_positive_polFan_extension
import Theorems.hex_b2.hex_56.Thm_GlobalTheory_T_exists_invariant_smoothProjective_refinement_polyFan
import Theorems.hex_93.hex_95.Thm_GlobalTheory_T_hasPolyhedralCover_balancedForms_CMField
import Theorems.hex_36.hex_bc.Thm_GlobalTheory_T_voronoi_fan_is_polyhedral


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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
namespace GlobalTheory.CompanionTheory.Ar.Fan
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) :
    ∃ φ : InvFun (𝓞 E), IsPolFan H.bar q φ ∧ NoSelfInt H.bar q φ ∧ GlobalTheory.TorRef.IsPosFn H φ := by
  have hpoly : IsPolyFan H.bar q (vorFun (𝓞 E) (Module.finrank ℤ (𝓞 E) * q)) :=
    GlobalTheory.T.voronoi_fan_is_polyhedral (𝓞 E) H.bar _ q (fun Y _ _ _ _ => GlobalTheory.T.hasPolyhedralCover_balancedForms_CMField E H Y) le_rfl
  have htw : IsTwInv H (vorFun (𝓞 E) (Module.finrank ℤ (𝓞 E) * q)) := fun σ _ n B => baseFun_twist _ _ _ σ n B
  obtain ⟨φ₁, f1, f2, f3, -⟩ := GlobalTheory.T.exists_invariant_smoothProjective_refinement_polyFan E H q _ (fun X _ _ _ _ => GlobalTheory.T.dominatesLinearFormsOnBalancedForms_cm E H X) hpoly htw
  obtain ⟨φ₂, k1, k2, -, k4, -, -⟩ := GlobalTheory.T.exists_homogeneous_positive_polFan_extension E H q φ₁ f1 f2 f3
  exact ⟨φ₂, k1, k2, k4⟩
end GlobalTheory.CompanionTheory.Ar.Fan
