-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embedsBy_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:18:56.14034+00:00
-- url     : https://prove2.me/submissions/55e4e3ee-ff2e-438e-81be-c15c2c653133

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_f1.hex_f4.Thm_GlobalTheory_AmpleSpan_EmbedsBy_affine_and_surjective
import Theorems.hex_41.hex_bb.Thm_GlobalTheory_AmpleSpan_EmbedsBy_of_inSpan
import Theorems.hex_29.hex_43.Thm_GlobalTheory_AmpleSpan_exists_embedsBy_of_isPullback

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
theorem _root_.solution [UniversallyClosed A.hom] (hL : L.IsLB) (hA : VeryAmpleAt A L N)
    {U : S.Opens} (hU : IsAffineOpen U) [IsAffine Y'] {φ : X' ⟶ A.left} {f' : X' ⟶ Y'}
    {g : Y' ⟶ U.toScheme} (sq : IsPullback φ f' A.hom (g ≫ U.ι)) {K : Type} [Fintype K]
    {ε : K → ℤ} (hε : ∑ k, ε k = N) {ι : Type} [Fintype ι]
    (t : ι → LB.Sec (LB.LinComb L (fun _ : K => φ) ε)) (ht : ∀ s, InSpan f' t s) :
    EmbedsBy f' t ∧ ∀ t₀ : LB.Sec (LB.LinComb L (fun _ : K => φ) ε),
      IsAffineOpen (nonzeroLocus t₀) ∧ ∀ r : ι → Γ(X', nonzeroLocus t₀),
        (∀ l, IsRatio (t l) t₀ (r l)) → Function.Surjective
          (MvPolynomial.eval₂Hom (f'.appLE ⊤ (nonzeroLocus t₀) le_top).hom r) := by
  have : UniversallyClosed f' :=
    MorphismProperty.of_isPullback (P := @UniversallyClosed) sq inferInstance
  obtain ⟨M, s, hs⟩ := exists_embedsBy_of_isPullback A hL hA hU sq hε
  exact ⟨hs.of_inSpan fun j => ht _, hs.affine_and_surjective fun j => ht _⟩
end GlobalTheory.AmpleSpan
