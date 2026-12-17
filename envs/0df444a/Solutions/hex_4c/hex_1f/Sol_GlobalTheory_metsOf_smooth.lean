-- Prove2me | solution 1 for GlobalTheory.metsOf_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:42:42.013972+00:00
-- url     : https://prove2.me/submissions/df043e06-bd10-4c9d-b57b-a6240dfb51d4

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_b0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricFlagCompactificationStatement
import Definitions.hex_67.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundaryStatement
import Definitions.hex_17.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodgeStatement
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_9f.hex_33.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_smoothOn_eigMet
import Theorems.hex_14.hex_63.Thm_GlobalTheory_ShFam_isOpen_not_liesIn
import Theorems.hex_34.hex_b2.Thm_GlobalTheory_T_eigen_metric_flag_compactification
import Theorems.hex_1c.hex_cd.Thm_GlobalTheory_T_eigen_metric_smooth_of_hodge
import Theorems.hex_ec.hex_85.Thm_GlobalTheory_T_hodge_metric_smooth_off_boundary
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (n : Pad.Letter S.Dw → ℤ), (∀ R : ℝ, 2 ≤ R → (cxSt D.what₂.LL).mSmooth _ σ _ (metsOf x Φ k (some R) σ n)) ∧ (cxSt D.what₂.LL).mSmooth _ σ _ (refMet x Φ k σ n) ∧ Var.Met.SmoothOn (metsOf x Φ k none σ n) {p | (Φ.C k).π (Var.base p) ∉ genBd s.T.Z} := by
  intro D A N j S κ s x Φ k σ n
  exact ⟨fun R hR => (GlobalTheory.T.eigen_metric_flag_compactification _ _ _ _ _ _ _ _ _ _ _ (Φ.C k) σ _ _ isOpen_univ
      (GlobalTheory.T.eigen_metric_smooth_of_hodge D A N j S κ s x _ R hR (GlobalTheory.T.hodge_metric_smooth_off_boundary D A N j S κ s x _)) n).2,
    (GlobalTheory.T.eigen_metric_flag_compactification _ _ _ _ _ _ _ _ _ _ _ (Φ.C k) σ _ _ isOpen_univ (x.smoothOn_eigMet _) n).2,
    (GlobalTheory.T.eigen_metric_flag_compactification _ _ _ _ _ _ _ _ _ _ _ (Φ.C k) σ _ _ (isOpen_not_liesIn _) (GlobalTheory.T.hodge_metric_smooth_off_boundary D A N j S κ s x _) n).2⟩
end GlobalTheory
