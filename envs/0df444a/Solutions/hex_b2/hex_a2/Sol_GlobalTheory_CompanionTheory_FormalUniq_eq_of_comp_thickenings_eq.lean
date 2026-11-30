-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalUniq.eq_of_comp_thickenings_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:09:02.182424+00:00
-- url     : https://prove2.me/submissions/ae7df242-e78a-4d04-830e-17e80a30dedb

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_0e.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismUniqueness
import Theorems.hex_b8.hex_e8.Thm_GlobalTheory_CompanionTheory_FormalClosed_isIso_of_isClosedImmersion_of_thickenings
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_isIso_of_isClosedImmersion_of_thickenings
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalUniq
namespace GlobalTheory.CompanionTheory.FormalUniq
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R →
    ∀ (X Z : Over (Spec (CommRingCat.of R))), IsProper X.hom → IsSeparated Z.hom →
    ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (b : ∀ e, (Y e).left ⟶ X.left),
      (∀ e, IsPullback (b e) (Y e).hom X.hom (thick R I e)) →
    ∀ g g' : X ⟶ Z, (∀ e, b e ≫ g.left = b e ≫ g'.left) → g = g' := by
  intro R _ _ I hI X Z hX hZ Y b hpb g g' hb
  have hw : g.left ≫ Z.hom = g'.left ≫ Z.hom := by rw [Over.w g, Over.w g']
  obtain ⟨L, hL1, hL2⟩ : ∃ L : X.left ⟶ pullback Z.hom Z.hom,
      L ≫ pullback.fst _ _ = g.left ∧ L ≫ pullback.snd _ _ = g'.left :=
    ⟨pullback.lift _ _ hw, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hfac : ∀ e : ℕ, ∃ h, h ≫ pullback.snd (pullback.diagonal Z.hom) L =
      pullback.fst X.hom (thick R I e) := by
    intro e
    have hfe : pullback.fst X.hom (thick R I e) ≫ g.left =
        pullback.fst X.hom (thick R I e) ≫ g'.left := by
      rw [← (hpb e).isoPullback_inv_fst, Category.assoc, Category.assoc, hb e]
    refine ⟨pullback.lift (pullback.fst X.hom (thick R I e) ≫ g.left)
      (pullback.fst X.hom (thick R I e)) ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, hL1]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hL2, hfe]
  haveI : IsIso (pullback.snd (pullback.diagonal Z.hom) L) :=
    GlobalTheory.CompanionTheory.FormalClosed.isIso_of_isClosedImmersion_of_thickenings R I hI X hX _ _ inferInstance hfac
  have hc := pullback.condition (f := pullback.diagonal Z.hom) (g := L)
  have e1 := congrArg (· ≫ pullback.fst Z.hom Z.hom) hc
  have e2 := congrArg (· ≫ pullback.snd Z.hom Z.hom) hc
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    hL1, hL2] at e1 e2
  exact Over.OverMorphism.ext
    ((cancel_epi (pullback.snd (pullback.diagonal Z.hom) L)).mp (e1.symm.trans e2))
end GlobalTheory.CompanionTheory.FormalUniq
