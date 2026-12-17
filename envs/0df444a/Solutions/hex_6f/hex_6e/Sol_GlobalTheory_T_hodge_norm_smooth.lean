-- Prove2me | solution 1 for GlobalTheory.T.hodge_norm_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:31.838017+00:00
-- url     : https://prove2.me/submissions/80056bff-320c-424f-b106-147a54c4a8cc

import Mathlib
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmooth
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_9e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmoothStatement
import Theorems.hex_ab.hex_af.Thm_GlobalTheory_ShFam_smoothOn_nrm_toCpt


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
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (i : Fin x.m), HodgeDomain.SmoothOn fun z : Pt D.what₂.Tau j (N - j) => (x.nrm κ.σ₀ i (s.toCpt L k z) : ℂ) := by
  first | exact @GlobalTheory.ShFam.smoothOn_nrm_toCpt | exact GlobalTheory.ShFam.smoothOn_nrm_toCpt | (intros; apply GlobalTheory.ShFam.smoothOn_nrm_toCpt <;> assumption)
end _root_.GlobalTheory.T
