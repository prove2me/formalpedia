-- Prove2me | solution 1 for GlobalTheory.T.metric_pullback_gram_and_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:17:40.298963+00:00
-- url     : https://prove2.me/submissions/ddc7d371-57fb-461d-be6e-9f14f293bfb1

import Mathlib
import Definitions.hex_84.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvariance
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvarianceStatement
import Theorems.hex_27.hex_b3.Thm_GlobalTheory_ShFam_MetLaws_metLaws
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s), (∀ (f : (s.fd k).dom) t, (coW (s.fd k) s.j_le f.1 (s.lab L k t))ᴴ * x.metW L k (s.zOf L k f) t * coW (s.fd k) s.j_le f.1 (s.lab L k t) = x.gramW L k f t ∧ (coOm (s.fd k) s.j_le f.1 (s.lab L k t))ᴴ * x.metOm L k (s.zOf L k f) t * coOm (s.fd k) s.j_le f.1 (s.lab L k t) = x.gramOm L k f t) ∧ ∀ g ∈ gammaU (s.fd k) s.j_le (s.lab L k), ∀ z ∈ DomI D.what₂.Tau j (N - j), ∀ t, (jW (g t) (z t))ᴴ * x.metW L k (moebI g z) t * jW (g t) (z t) = x.metW L k z t ∧ (kapQ (g t) (z t))ᴴ * x.metOm L k (moebI g z) t * kapQ (g t) (z t) = x.metOm L k z t := by
  first | exact @GlobalTheory.ShFam.MetLaws.metLaws | exact GlobalTheory.ShFam.MetLaws.metLaws | (intros; apply GlobalTheory.ShFam.MetLaws.metLaws <;> assumption)
end _root_.GlobalTheory.T
