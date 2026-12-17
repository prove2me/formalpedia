-- Prove2me | solution 1 for GlobalTheory.T.differentiableOn_log_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:13:08.388081+00:00
-- url     : https://prove2.me/submissions/da5e35a5-221c-440a-9664-93493a2df568

import Mathlib
import Definitions.hex_ae.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnLogChart
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_21.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnLogChartStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_43.hex_cb.Thm_GlobalTheory_ShFam_Hor_LogCh_differentiableOn_lam_of_isLogChart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (σ : κ.c.F →+* ℂ) (n g r k : ℕ) (ch : OpenPartialHomeomorph (CxPts (genStr s.T.Z) σ) (Fin n → ℂ)) (ex : ExpMaps s.T.Z σ g) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ), IsLogChart k ch ex lam ρ → DifferentiableOn ℂ lam (logDom n k) := by
  first | exact @GlobalTheory.ShFam.Hor.LogCh.differentiableOn_lam_of_isLogChart | exact GlobalTheory.ShFam.Hor.LogCh.differentiableOn_lam_of_isLogChart | (intros; apply GlobalTheory.ShFam.Hor.LogCh.differentiableOn_lam_of_isLogChart <;> assumption)
end _root_.GlobalTheory.T
