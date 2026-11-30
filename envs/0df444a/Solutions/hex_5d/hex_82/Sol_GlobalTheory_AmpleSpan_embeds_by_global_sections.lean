-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embeds_by_global_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:22:16.290084+00:00
-- url     : https://prove2.me/submissions/cca2db98-6f4e-444e-8d09-862d31604252

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_4a.hex_19.Thm_GlobalTheory_AmpleSpan_embedsBy_of_isPullback
import Theorems.hex_cc.hex_12.Thm_P2M_GlobalTheory_AmpleSpan_comp_topIso_inv___8ecdfd5082ac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution [IsAffine S] [UniversallyClosed A.hom] (hL : L.IsLB) (hA : VeryAmpleAt A L N)
    {ι : Type} [Fintype ι] (t : ι → H0 L N) (ht : ∀ s, InSpan A.hom t s) : EmbedsBy A.hom t :=
  (embedsBy_of_isPullback A hL hA (isAffineOpen_top S) (g := 𝟙 S ≫ S.topIso.inv)
    (by rw [comp_topIso_inv_ι]; exact IsPullback.of_id_fst) (by simp) t ht).1
end GlobalTheory.AmpleSpan
