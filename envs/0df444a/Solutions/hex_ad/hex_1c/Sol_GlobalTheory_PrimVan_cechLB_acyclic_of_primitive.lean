-- Prove2me | solution 1 for GlobalTheory.PrimVan.cechLB_acyclic_of_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:27:14.723893+00:00
-- url     : https://prove2.me/submissions/8e6e4b1b-4caf-4d37-bc44-e844b037f483

import Mathlib
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_ac.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProd
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_b8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosed
import Theorems.hex_16.hex_13.Thm_GlobalTheory_AbLaw_cechLB_homology_finite_of_affine_cover
import Theorems.hex_41.hex_db.Thm_GlobalTheory_AbLaw_finrank_cechLB_homology_extProd
import Theorems.hex_50.hex_47.Thm_GlobalTheory_PrimVan_acyclic_of_kuenneth
import Theorems.hex_aa.hex_fd.Thm_GlobalTheory_PrimVan_lbIso_pull_mul
import Theorems.hex_66.hex_b2.Thm_GlobalTheory_PrimVan_subsingleton_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PrimVan
namespace GlobalTheory.PrimVan
theorem _root_.solution :
    ∀ (K : Type) [Field K] (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B],
      IsAbelianScheme B → IsProjBy B.hom → ∀ M : LB B.left, M.IsLB →
      (∃ u : LB.Gen (abelian₂ B M), u.IsGen) → ¬ Triv M →
      ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → B.left.Opens), (∀ i, IsAffineOpen (D i)) →
        ⨆ i, D i = ⊤ → ∀ n, (cechLB B.hom M D).ExactAt n ∧ IsZero ((cechLB B.hom M D).homology n) ∧
          Module.finrank K ((cechLB B.hom M D).homology n) = 0 := by
  intro K _ B _ _ hB hP M hM hu hn κ _ _ D hD hc n
  have := hB.proper
  have h := acyclic_of_kuenneth GlobalTheory.AbLaw.finrank_cechLB_homology_extProd hB hM (lbIso_pull_mul hM hu) (subsingleton_sec hB hM hu hn)
    hD hc (GlobalTheory.AbLaw.cechLB_homology_finite_of_affine_cover K _ _ M κ D hM inferInstance hP hD hc)
    (GlobalTheory.AbLaw.cechLB_homology_finite_of_affine_cover K _ _ _ κ D (Inh.trivLB_isLB _) inferInstance hP hD hc) n
  have hz := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 h
  have := ModuleCat.isZero_iff_subsingleton.1 hz
  exact ⟨h, hz, Module.finrank_zero_of_subsingleton⟩
end GlobalTheory.PrimVan
