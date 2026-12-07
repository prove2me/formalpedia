-- Prove2me | solution 1 for GlobalTheory.SymChart.exists_isBundleIso_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:43:28.037657+00:00
-- url     : https://prove2.me/submissions/319c9928-a19b-469b-aada-670cdbad309d

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFraming
import Theorems.hex_1a.hex_09.Thm_GlobalTheory_SymChart_exists_isBundleIso_of_gen
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.SymChart
theorem _root_.solution : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k), IsRegSurf p → ∀ (P : PPAS S), IsArithVar (P.A.hom ≫ p) (P.g + 1) → ∀ (h : VMetric p (omega P.A) P.g) (L : HermLB (P.A.hom ≫ p)), IsTheta P L.B → ∀ (σ : k →+* ℂ) (c : AlgChart p σ 1) (τ : V 1 → Matrix (Fin P.g) (Fin P.g) ℂ) (ex : Pt (V 1) P.g → CxPts (P.A.hom ≫ p) σ) (j : Fl P.g → Pt (V 1) P.g → ℂ) (m : Pt (V 1) P.g → ℝ), IsPeriodChart h c τ ex → IsFramed L c.e.target τ ex j m → IsDatum c.e.target τ (stdLat P.g) j m → ∀ v ∈ c.e.target, ∃ B' ⊆ c.e.target, IsOpen B' ∧ v ∈ B' ∧ ∃ ι, GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsBundleIso B' τ (stdLat P.g) (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulPullFactor (-1) j) j ι := by
  intro k _ S p _ P _ h L hθ σ c τ ex j m H hF _ v hv
  obtain ⟨-, -, hSym, -⟩ := hθ
  obtain ⟨U, hsU, t, ht⟩ := hSym ((c.e.symm v).1 (IsLocalRing.closedPoint ℂ))
  obtain ⟨φ, hφ⟩ := exists_isBundleIso_of_gen H L hF U t ht
  exact ⟨_, inter_subset_left, c.e.isOpen_inter_preimage_symm (isOpen_ptsIn U),
    ⟨hv, mem_ptsIn.2 hsU⟩, φ, hφ⟩
end GlobalTheory.SymChart
