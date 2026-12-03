-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.exists_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:38.975426+00:00
-- url     : https://prove2.me/submissions/e1de1050-1c8d-4a00-8595-cd9c0d850250

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {S X : Scheme.{0}} [IsAffine S] (f : X ⟶ S) [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) : ∃ s : Finset Γ(X, U), 1 ∈ s ∧
      Subring.closure (Set.range (f.appLE ⊤ U (le_preimage_top f _)) ∪
        Set.range (fun x : s ↦ x.1)) = ⊤ := by
  classical
  have h := f.finiteType_appLE (isAffineOpen_top S) hU (le_preimage_top f U)
  algebraize [(f.appLE ⊤ U (le_preimage_top f _)).hom]
  obtain ⟨s, hs⟩ := h.out
  refine ⟨insert 1 s, Finset.mem_insert_self _ _, top_le_iff.1 ?_⟩
  have h2 := congrArg Subalgebra.toSubring hs
  rw [Algebra.adjoin_eq_ring_closure] at h2
  refine h2.ge.trans (Subring.closure_mono (Set.union_subset_union subset_rfl fun x hx ↦ ?_))
  exact ⟨⟨x, Finset.mem_insert_of_mem hx⟩, rfl⟩
end GlobalTheory.BasicOpenLocalExtension
