-- Prove2me | solution 1 for GlobalTheory.PeriodChartLattice.ex_transl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:29:29.184975+00:00
-- url     : https://prove2.me/submissions/44ee2cb4-1b07-4210-842f-1f98ebdfb4d3

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_84.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartLatticeInvariance
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_0a.hex_a3.Thm_GlobalTheory_TorsionForm_IsPeriodChart_isUnifChart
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
open GlobalTheory GlobalTheory.PeriodChartLattice
namespace GlobalTheory.PeriodChartLattice
theorem _root_.solution : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k) (P : PPAS S) (h : VMetric p (omega P.A) P.g) (σ : k →+* ℂ) (c : AlgChart p σ 1) (τ : V 1 → Matrix (Fin P.g) (Fin P.g) ℂ) (ex : Pt (V 1) P.g → CxPts (P.A.hom ≫ p) σ), IsPeriodChart h c τ ex → ∀ l ∈ stdLat P.g, ∀ Q ∈ cov c.e.target P.g, ex (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l Q) = ex Q := by
  intro k _ S p P h σ c τ ex H l hl Q hQ
  obtain ⟨v, z⟩ := Q
  have hv : v ∈ c.e.target := hQ.1
  have H' := (IsPeriodChart.isUnifChart H).2.2 v hv
  exact (H'.2.2 (z + GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.per (τ v) l) z).2 ⟨l, hl, rfl⟩
end GlobalTheory.PeriodChartLattice
