-- Prove2me | solution 1 for GlobalTheory.BlockHeight.htOf_blk_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:29:43.296133+00:00
-- url     : https://prove2.me/submissions/1407a49f-4b6f-4c7f-a188-6829d20ea5c1

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicHeightBlockDiagonalEmbeddingLeMul
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_AdelicU_inv_le_htOf
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.BlockHeight
open scoped NNReal
open GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation Formalism.UG
variable {p q d : ℕ} (e : Fin p ⊕ Fin q ≃ Fin d)
namespace GlobalTheory.BlockHeight
theorem _root_.solution {R : Type} [CommRing R] {N₁ : Matrix (Fin p) (Fin p) R → ℝ≥0} {N₂ : Matrix (Fin q) (Fin q) R → ℝ≥0}
    {N : Matrix (Fin d) (Fin d) R → ℝ≥0} (hN : ∀ a b, N (blk e a b) ≤ max (N₁ a) (N₂ b))
    (X : GL (Fin d) R) (x : GL (Fin p) R) (y : GL (Fin q) R)
    (h1 : (X : Matrix (Fin d) (Fin d) R) = blk e (x : Matrix (Fin p) (Fin p) R) (y : Matrix (Fin q) (Fin q) R))
    (h2 : ((X⁻¹ : GL (Fin d) R) : Matrix (Fin d) (Fin d) R) =
      blk e ((x⁻¹ : GL (Fin p) R) : Matrix (Fin p) (Fin p) R) ((y⁻¹ : GL (Fin q) R) : Matrix (Fin q) (Fin q) R)) :
    htOf N X ≤ htOf N₁ x * htOf N₂ y := by
  have hx := one_le_htOf N₁ x
  have hy := one_le_htOf N₂ y
  refine max_le (one_le_mul_of_one_le_of_one_le hx hy) (max_le ?_ ?_)
  · rw [h1]
    refine (hN _ _).trans (max_le ?_ ?_)
    · exact (le_htOf N₁ x).trans (le_mul_of_one_le_right' hy)
    · exact (le_htOf N₂ y).trans (le_mul_of_one_le_left' hx)
  · rw [h2]
    refine (hN _ _).trans (max_le ?_ ?_)
    · exact (inv_le_htOf N₁ x).trans (le_mul_of_one_le_right' hy)
    · exact (inv_le_htOf N₂ y).trans (le_mul_of_one_le_left' hx)
end GlobalTheory.BlockHeight
