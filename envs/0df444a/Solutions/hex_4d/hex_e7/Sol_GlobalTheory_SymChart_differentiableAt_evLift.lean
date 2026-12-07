-- Prove2me | solution 1 for GlobalTheory.SymChart.differentiableAt_evLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:33:49.202241+00:00
-- url     : https://prove2.me/submissions/9ad9e30d-1c7c-4e25-8d64-9baf203d7632

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFraming
import Theorems.hex_aa.hex_41.Thm_GlobalTheory_SymChart_mem_ptsIn_liftPt
import Theorems.hex_ed.hex_8e.Thm_GlobalTheory_SymChart_ev_liftPt
import Theorems.hex_6d.hex_42.Thm_GlobalTheory_SymChart_evLift_of_mem
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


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
noncomputable section
open GlobalTheory GlobalTheory.SymChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (transl per IsBundleIso mulPullFactor)
variable {k : Type} [CommRing k] {X : Scheme.{0}} {q : X ⟶ Sp k} {σ : k →+* ℂ}
namespace GlobalTheory.SymChart
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : Set E}
    {ex : E → CxPts q σ} (hex : IsHolTo T (fun b => (ex b).1)) (O : X.Opens) (W : O.toScheme.Opens)
    (s : Γ(O.toScheme, W)) {P : E} (hP : P ∈ T) (hO : ex P ∈ ptsIn q σ O)
    (hW : liftPt O (ex P) hO ∈ ptsIn (O.ι ≫ q) σ W) :
    DifferentiableAt ℂ (fun Q => evLift O W s (ex Q)) P := by
  obtain ⟨ho, hd⟩ := hex (O.ι ''ᵁ W) ((O.ι.appIso W).inv s)
  have hPN : P ∈ {b ∈ T | ⊤ ≤ (ex b).1 ⁻¹ᵁ (O.ι ''ᵁ W)} :=
    ⟨hP, (mem_ptsIn_liftPt O _ hO W).1 hW⟩
  have hsub : O.ι ''ᵁ W ≤ O := Scheme.Opens.ι_image_le O W
  refine (hd.differentiableAt (ho.mem_nhds hPN)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hPN] with Q hQ
  have hQO : ex Q ∈ ptsIn q σ O := ptsIn_mono hsub hQ.2
  rw [evLift_of_mem O W s hQO, ev_liftPt]
  rfl
end GlobalTheory.SymChart
