-- Prove2me | solution 2 for GlobalTheory.T.exists_ringHom_order_pi_matrix_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:53:54.832712+00:00
-- url     : https://prove2.me/submissions/1cec1481-47ff-4fa4-8cb6-b298037ca827

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOrderPiMatrixEmbeddings
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_2c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOrderPiMatrixEmbeddingsStatement
import Theorems.hex_ff.hex_bd.Thm_GlobalTheory_UPel_HT_SplitC_exists_ringHom_pi_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), ∃ φ : D.O →+* ((D.F →+* ℂ) → Matrix (Fin D.m) (Fin D.m) ℂ), (∀ (c : 𝓞 D.F) τ, φ (algebraMap (𝓞 D.F) D.O c) τ = Matrix.scalar (Fin D.m) (τ (c : D.F))) ∧ Submodule.span ℂ (Set.range φ) = ⊤ := by
  first | exact @GlobalTheory.UPel.HT.SplitC.exists_ringHom_pi_matrix | exact GlobalTheory.UPel.HT.SplitC.exists_ringHom_pi_matrix | (intros; apply GlobalTheory.UPel.HT.SplitC.exists_ringHom_pi_matrix <;> assumption)
end _root_.GlobalTheory.T
