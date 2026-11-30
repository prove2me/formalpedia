-- Prove2me | solution 1 for GlobalTheory.memKL_iff_of_kTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:43.927669+00:00
-- url     : https://prove2.me/submissions/cfbbab4c-a31e-4601-9fbb-395296af566a

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Theorems.hex_08.hex_19.Thm_GlobalTheory_memKL_one
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} (hL : L.IsLB)
    (hk : Out.KTriv A L) {T : Over S} (x : T ⟶ A) : MemKL A L x ↔ ∃ z : T ⟶ 𝟙_ (Over S), z ≫ η[A] = x := by
  refine ⟨fun hx => ⟨toUnit T, Over.OverMorphism.ext (T.left.affineCover.hom_ext _ _ fun i => ?_)⟩, ?_⟩
  · obtain ⟨R, ⟨e⟩⟩ : ∃ R : CommRingCat.{0}, Nonempty (Spec R ≅ T.left.affineCover.X i) :=
      ⟨_, ⟨(T.left.affineCover.X i).isoSpec.symm⟩⟩
    let u : Over.mk ((e.hom ≫ T.left.affineCover.f i) ≫ T.hom) ⟶ T := Over.homMk (e.hom ≫ T.left.affineCover.f i) rfl
    have h₁ : u ≫ toUnit T ≫ η[A] = u ≫ x := by
      rw [← Category.assoc, comp_toUnit]
      exact (hk R _ (u ≫ x) (hx.comp u)).symm
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc e.hom]
    exact congrArg (fun q => q.left) h₁
  · rintro ⟨z, rfl⟩
    rw [toUnit_unique z (toUnit T)]
    exact memKL_one hL T
end GlobalTheory
