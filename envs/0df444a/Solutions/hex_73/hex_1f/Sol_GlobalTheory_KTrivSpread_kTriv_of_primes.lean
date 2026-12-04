-- Prove2me | solution 1 for GlobalTheory.KTrivSpread.kTriv_of_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:35:51.006171+00:00
-- url     : https://prove2.me/submissions/8fb0818e-a449-40c1-99ef-c53bab95f89e

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivOfGeneric
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Theorems.hex_fc.hex_c2.Thm_GlobalTheory_KTrivSpread_mono_of_finite
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_AmpleStabFinite_isFinite_of_relAmple
import Theorems.hex_48.hex_59.Thm_GlobalTheory_UU_TrivTwist_inK_iff_trivial_twist
import Theorems.hex_12.hex_ba.Thm_GlobalTheory_UU_TwistKer_exists_closed_twist_kernel
import Theorems.hex_c1.hex_ce.Thm_GlobalTheory_UU_kTriv_iff_forall
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.UU
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KTrivSpread
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left}
namespace GlobalTheory.KTrivSpread
theorem _root_.solution (hG : GlobalFnsSt) (R : Type) [CommRing R] (B : Over (Spec (CommRingCat.of R))) [GrpObj B]
    [IsCommMonObj B] (hB : IsAbelianScheme B) (N : LB B.left) (hN : N.IsLB) (ha : RelAmple B N)
    (h : ∀ p : PrimeSpectrum R, ∃ (V : Type) (_ : CommRing V) (ψ : R →+* V),
      p ∈ Set.range (PrimeSpectrum.comap ψ) ∧ TrivAlong B N (spMap ψ)) : KTriv B N := by
  obtain ⟨d, -, n, s, hs⟩ := (GlobalTheory.Unif.relAmple_iff_veryAmpleBy R B N hN).1 ha
  obtain ⟨hO, -, hK⟩ := GlobalTheory.UU.TrivTwist.inK_iff_trivial_twist _ B N hN
  obtain ⟨H, k, hk, hH⟩ := GlobalTheory.UU.TwistKer.exists_closed_twist_kernel hG R B hB ⟨_, isLB_pw hN _, n, s, hs⟩ N (pw N 0) hN hO
  have hfin : IsFinite H.hom := GlobalTheory.AmpleStabFinite.isFinite_of_relAmple hG R B hB N (pw N 0) hN hO ha H k hk hH
  have hrep : ∀ (T : Over (Spec (CommRingCat.of R))) (x : T ⟶ B), InK B N x ↔ ∃ y : T ⟶ H, y ≫ k = x :=
    fun T x => (hK _ rfl T x).trans (hH T x)
  have hm : Mono k := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono k.left))
  obtain ⟨e, he⟩ := (hrep _ _).1 (inK_one hN (𝟙_ _))
  have he' : ∀ T : Over (Spec (CommRingCat.of R)), (toUnit T ≫ e) ≫ k = 1 := fun T => by
    rw [Category.assoc, he, MonObj.comp_one]
  have hmono : Mono H.hom := by
    refine mono_of_finite H.hom e.left fun p => ?_
    obtain ⟨V, _, ψ, hψ, hV⟩ := h p
    refine ⟨V, inferInstance, ψ, hψ, fun T a y hy => ?_⟩
    let y' : Over.mk (a ≫ spMap ψ) ⟶ H := Over.homMk y hy
    have e₁ : y' = toUnit _ ≫ e := by
      rw [← cancel_mono k, he']
      exact hV _ a rfl _ ((hrep _ _).2 ⟨y', rfl⟩)
    exact (congrArg (fun q => q.left) e₁).trans (Category.assoc _ _ _)
  refine kTriv_iff_forall.2 fun T x hx => ?_
  obtain ⟨y, rfl⟩ := (hrep T x).1 hx
  have e₁ : y = toUnit T ≫ e :=
    Over.OverMorphism.ext ((cancel_mono H.hom).1 ((Over.w y).trans (Over.w (toUnit T ≫ e)).symm))
  rw [e₁, he']
end GlobalTheory.KTrivSpread
