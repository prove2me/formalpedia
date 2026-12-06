-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FibGr.free_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:10:19.184634+00:00
-- url     : https://prove2.me/submissions/24178c78-1258-4ba9-91f5-207b1a48cf42

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
import Definitions.hex_23.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCechCohomologyFinite
import Definitions.hex_51.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverCupActionBasis
import Definitions.hex_15.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishing
import Definitions.hex_34.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherian
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_90.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobSerre
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Definitions.hex_cc.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PreimageMono
import Theorems.hex_2b.hex_80.Thm_GlobalTheory_CompanionTheory_FibGr_sq_inY
import Theorems.hex_d4.hex_41.Thm_GlobalTheory_CompanionTheory_FibGr_frame_at
import Theorems.hex_60.hex_10.Thm_GlobalTheory_CompanionTheory_FibGr_jf_rs
import Theorems.hex_f2.hex_d1.Thm_CrystallineSemistableComparison_B_P_fib
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_CompanionTheory_ChartAlg_eq_specMap
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_ChartAlg_evalAt_specMap
import Theorems.hex_d1.hex_68.Thm_GlobalTheory_CompanionTheory_ChartAlg_fromSpec_comp
import Theorems.hex_fd.hex_7a.Thm_GlobalTheory_CompanionTheory_ChartAlg_top_le_fromSpec
import Theorems.hex_a7.hex_2d.Thm_GlobalTheory_CompanionTheory_FibGr_free_of_frame
import Theorems.hex_38.hex_84.Thm_GlobalTheory_CompanionTheory_FibGr_isLift_res
import Theorems.hex_28.hex_14.Thm_GlobalTheory_CompanionTheory_GrVB_isLift_res
import Theorems.hex_fc.hex_85.Thm_GlobalTheory_CompanionTheory_LocGrStep_loc_gr
import Theorems.hex_3d.hex_24.Thm_GlobalTheory_T_coordinates_restrict_affine_open
import Theorems.hex_de.hex_71.Thm_P2M_CrystallineSemistableComparison_Pb_Site_poly_all__af80d206028e
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.ChartAlg (fromSpec_comp top_le_fromSpec eq_specMap evalAt_specMap)
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) (γ : DividedPowers I) (p : ℕ)
variable {q κ γ p}
namespace GlobalTheory.CompanionTheory.FibGr
theorem _root_.solution (hp : p ≠ 0) (hn : IsNilpotent (p : R)) {V W : X.Opens} (h : W ≤ V) (hW : IsAffineOpen W) {d : ℕ}
    (c : Coord q V d) {u : Fin d → ∀ T : Thick (nlFun γ p X q κ), T.B}
    (hu : IsLift (fib hI q κ γ p) (jF hI q κ ⁻¹ᵁ V) (fun i => jf hI q κ V (c.t i)) u) (r : ℕ) :
    Free (fib hI q κ γ p) (jF hI q κ ⁻¹ᵁ W) (SQ q κ γ p W) r u := by
  obtain ⟨c', hc'⟩ := GlobalTheory.T.coordinates_restrict_affine_open c h hW
  have hu' : IsLift (fib hI q κ γ p) (jF hI q κ ⁻¹ᵁ W) (fun i => jf hI q κ W (c'.t i)) u :=
    isLift_res _ (preimage_mono' hI h) hu fun i => by rw [hc', jf_rs]
  obtain ⟨E, σ, θ, hGr, hbot, hco, hσ, hpt⟩ := frame_at hI hp hn c' u hu'
  obtain ⟨Qp, hQp⟩ := CrystallineSemistableComparison.Pb.Site.poly_all' γ p hp q κ ⊤ (Or.inl rfl) {W}
  exact free_of_frame _ GlobalTheory.CompanionTheory.LocGrStep.loc_gr (fun T => sq_inY hI _ T.property) u _ E σ θ hGr hbot hco hσ hpt Qp r
    (fun r' _ => (hQp r').1)
end GlobalTheory.CompanionTheory.FibGr
