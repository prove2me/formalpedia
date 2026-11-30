-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceRing.mem_of_isIntegral_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:49:35.843822+00:00
-- url     : https://prove2.me/submissions/2e111964-9237-4a17-a252-f5371ab6fc2f

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdeal
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_3b.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfIsIntegralLoc
import Theorems.hex_a6.hex_d1.Thm_PositivityTheory_Xgn_SequenceRing_adjoin_int_le
import Theorems.hex_6e.hex_15.Thm_PositivityTheory_Xgn_SequenceRing_exists_den
import Theorems.hex_54.hex_7d.Thm_PositivityTheory_Xgn_SequenceRing_isUnit_den
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceRing
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  (O : Type) [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
include m
namespace PositivityTheory.Xgn.SequenceRing
theorem _root_.solution (s : Set Ω) (hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin ℤ s)
    (hB : ∀ a : Ω, _root_.IsIntegral (Algebra.adjoin ℤ s) a → a ∈ Algebra.adjoin ℤ s) {a : Ω}
    (ha : _root_.IsIntegral (Algebra.adjoin O s) a) : a ∈ Algebra.adjoin O s := by
  let emb : Algebra.adjoin ℤ s →+* Algebra.adjoin O s :=
    incl _ _ fun _ hb => adjoin_int_le O s hb
  letI : Algebra (Algebra.adjoin ℤ s) (Algebra.adjoin O s) := emb.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℤ s) (Algebra.adjoin O s) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M : Submonoid (Algebra.adjoin ℤ s) := (IsUnit.submonoid (Algebra.adjoin O s)).comap emb
  haveI : IsLocalization M (Algebra.adjoin O s) := by
    refine (isLocalization_iff M _).2 ⟨fun d => d.2, fun z => ?_, fun {u v} h => ⟨1, ?_⟩⟩
    · obtain ⟨d, hd, hz⟩ := exists_den m O (Algebra.adjoin ℤ s) hA s Algebra.subset_adjoin z.2
      refine ⟨⟨⟨_, hz⟩, ⟨⟨_, hA d⟩, isUnit_den m O _ hd _ rfl⟩⟩, Subtype.ext ?_⟩
      exact mul_comm (z : Ω) (algebraMap A Ω d)
    · have : u = v := Subtype.ext (congrArg (fun z : Algebra.adjoin O s => (z : Ω)) h)
      rw [this]
  obtain ⟨d, hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M a ha
  have h1 : ((d : Algebra.adjoin ℤ s) : Ω) * a ∈ Algebra.adjoin O s := adjoin_int_le O s (hB _ hd)
  obtain ⟨w, hw⟩ := IsUnit.exists_left_inv (show IsUnit (emb d) from d.2)
  have hw' : (w : Ω) * ((d : Algebra.adjoin ℤ s) : Ω) = 1 := congrArg Subtype.val hw
  have : a = (w : Ω) * (((d : Algebra.adjoin ℤ s) : Ω) * a) := by rw [← _root_.mul_assoc, hw', _root_.one_mul]
  rw [this]
  exact mul_mem w.2 h1
end PositivityTheory.Xgn.SequenceRing
