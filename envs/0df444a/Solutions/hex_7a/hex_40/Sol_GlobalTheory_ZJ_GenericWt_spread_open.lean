-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.spread_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:43:10.19693+00:00
-- url     : https://prove2.me/submissions/483c7c93-1c61-499a-a607-cda2bd3133d2

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_88.Thm_GlobalTheory_generic_of_dense_fibres
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] (X : Over (Sp R))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {Sg : Set (Sp R)} (hD : Dense Sg)
include hD
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution (V : X.left.Opens)
    (H : ∀ x ∈ Sg, ∃ (K : Type) (_ : Field K) (t : Sp K ⟶ Sp R), Set.range t = {x} ∧
      ∀ (T : Over (Sp K)) (φ : Over.mk (T.hom ≫ t) ⟶ X), ⊤ ≤ φ.left ⁻¹ᵁ V)
    (T : Over (Sp (FractionRing R))) (φ : Over.mk (T.hom ≫ Out.jK R) ⟶ X) : ⊤ ≤ φ.left ⁻¹ᵁ V := by
  obtain ⟨a, ha0, ha⟩ := (generic_of_dense_fibres R X Sg hD).2.2 V fun y hy => by
    obtain ⟨K, _, t, ht, h⟩ := H _ hy
    have : y ∈ Set.range (pullback.fst X.hom t) := by
      rw [Scheme.Pullback.range_fst, ht]
      rfl
    obtain ⟨y', rfl⟩ := this
    exact h (Over.mk (pullback.snd X.hom t)) (Over.homMk (pullback.fst X.hom t) pullback.condition)
      (Set.mem_univ y')
  intro y _
  refine ha _ fun h => ha0 ?_
  have e : X.hom (φ.left y) = Out.jK R (T.hom y) := by
    rw [← Scheme.Hom.comp_apply, Over.w φ]
    rfl
  rw [e] at h
  have h' : algebraMap R (FractionRing R) a ∈ (T.hom y).asIdeal := h
  have hb : (T.hom y).asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ _ (T.hom y).isPrime
  rw [hb, Ideal.mem_bot] at h'
  exact (IsFractionRing.injective R (FractionRing R)) (h'.trans (map_zero _).symm)
end GlobalTheory.ZJ.GenericWt
