-- Prove2me | solution 1 for GlobalTheory.T.gram_invariant_under_group_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:37:17.224847+00:00
-- url     : https://prove2.me/submissions/4650cae5-b9a5-40a4-a699-0ae60c3f3e2b

import Mathlib
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupAction
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupActionStatement
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_FrameGam_gram_lact
import Theorems.hex_8a.hex_80.Thm_GlobalTheory_MajInv_gram_lact
import Theorems.hex_48.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_gram_lact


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
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (g₀ : GL (Fin N) D.host.E), g₀ ∈ (s.fd k).Γ → ∀ (f f' : (s.fd k).dom), f'.1 = ReciprocityTheory.ChartRestriction.G.FD.lact g₀ f.1 → ∀ t, x.gramW L k f' t = x.gramW L k f t ∧ x.gramOm L k f' t = x.gramOm L k f t := by
  first | exact @GlobalTheory.FrameGam.gram_lact | exact GlobalTheory.FrameGam.gram_lact | (intros; apply GlobalTheory.FrameGam.gram_lact <;> assumption)
end _root_.GlobalTheory.T
