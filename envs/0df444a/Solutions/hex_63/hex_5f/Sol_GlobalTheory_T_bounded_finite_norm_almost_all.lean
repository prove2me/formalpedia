-- Prove2me | solution 1 for GlobalTheory.T.bounded_finite_norm_almost_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T07:04:01.937544+00:00
-- url     : https://prove2.me/submissions/7595a2e3-8709-48cf-b4b1-d5837d3205a3

import Mathlib
import Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAll
import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_00.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAllStatement
import Theorems.hex_d6.hex_17.Thm_GlobalTheory_CovHt_Link_nrmFin_one_bdQ_le
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (k : s.Comp), ∃ c : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ, (Function.support c).Finite ∧ ∀ v e y, (bdQ P k).nrmFin v 1 1 e y ≤ Real.exp (c v) := by
  first | exact @GlobalTheory.CovHt.Link.nrmFin_one_bdQ_le | exact GlobalTheory.CovHt.Link.nrmFin_one_bdQ_le | (intros; apply GlobalTheory.CovHt.Link.nrmFin_one_bdQ_le <;> assumption)
end _root_.GlobalTheory.T
