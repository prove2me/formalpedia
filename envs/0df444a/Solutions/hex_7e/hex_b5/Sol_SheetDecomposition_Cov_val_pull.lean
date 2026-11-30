-- Prove2me | solution 1 for SheetDecomposition.Cov.val_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:27.940371+00:00
-- url     : https://prove2.me/submissions/f58d7ce4-5414-471a-9b77-1c2b346bfa4f

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Theorems.hex_0d.hex_5e.Thm_SheetDecomposition_Cov_centre_eq
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_74.hex_3b.Thm_SheetDecomposition_CovSch_centre_spMap
import Theorems.hex_76.hex_41.Thm_SheetDecomposition_CovSch_val_comp
import Theorems.hex_aa.hex_83.Thm_SheetDecomposition_CovSch_val_congr
import Theorems.hex_0f.hex_f0.Thm_SheetDecomposition_CovSch_val_spMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}
namespace SheetDecomposition.Cov
theorem _root_.solution (hdom : ξ ≫ f = spMap fn ≫ ξ₀) (U : Y.Opens) (h₀ : centre ξ₀ ∈ U) (W : X.Opens)
    (hW : W ≤ f ⁻¹ᵁ U) (h : centre ξ ∈ W) (r : Γ(Y, U)) :
    val ξ W h ((f.appLE U W hW).hom r) = fn (val ξ₀ U h₀ r) := by
  rw [val_comp ξ f U W hW h (by rw [centre_eq hdom]; exact h₀),
    val_congr hdom U _ (by rw [centre_spMap]; exact h₀), val_spMap fn ξ₀ U h₀]
end SheetDecomposition.Cov
