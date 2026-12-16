-- Prove2me | solution 1 for GlobalTheory.T.polynomial_numerator_linear_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:30:39.532039+00:00
-- url     : https://prove2.me/submissions/5ac8c6ed-535b-4f15-9b5a-b17e8dd8464a

import Mathlib
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_3d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtensionStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c9.hex_92.Thm_GlobalTheory_NumLRename_numL_rename_of_agree
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A ι : Type} (num : Multiset A → ℝ) (d : ℕ) (w : ι → A) (Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (c : ℝ), (∀ μ : Multiset ι, Multiset.card μ = d → num (μ.map w) = Ψ ((μ.map MvPolynomial.X).prod) / c) → ∀ P : MvPolynomial ι ℝ, P.IsHomogeneous d → numL num d (MvPolynomial.rename w P) = Ψ P / c := by
  first | exact @GlobalTheory.NumLRename.numL_rename_of_agree | exact GlobalTheory.NumLRename.numL_rename_of_agree | (intros; apply GlobalTheory.NumLRename.numL_rename_of_agree <;> assumption)
end _root_.GlobalTheory.T
