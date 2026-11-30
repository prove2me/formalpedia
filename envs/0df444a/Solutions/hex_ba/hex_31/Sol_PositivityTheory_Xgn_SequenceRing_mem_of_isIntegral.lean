-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceRing.mem_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:08.859417+00:00
-- url     : https://prove2.me/submissions/79f00605-4ccb-4bd3-82ff-5daec80a0be7

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdeal
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_3b.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfIsIntegralLoc
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_75.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_exists_frac_genMap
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
namespace PositivityTheory.Xgn.SequenceRing
theorem _root_.solution (T : CoordTie ℤ ξ x) (hn : ∀ q : Cpt ξ, IsIntegrallyClosed (X.presheaf.stalk q.1))
    {c : κ} (hc : x c ≠ 0) {a : Ω} (ha : _root_.IsIntegral (Algebra.adjoin ℤ (Set.range fun j => x j / x c)) a) :
    a ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c) := by
  refine (T.ring c hc a).2 fun p hp => ?_
  have hcl := hn p
  have hinj : Function.Injective (genMap ξ p) := T.gen.inj p
  let _ : Algebra (X.presheaf.stalk p.1) Ω := (genMap ξ p).toAlgebra
  have hmap : ∀ x, algebraMap (X.presheaf.stalk p.1) Ω x = genMap ξ p x := fun _ => rfl
  have : IsDomain (X.presheaf.stalk p.1) := hinj.isDomain _
  have : FaithfulSMul (X.presheaf.stalk p.1) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing (X.presheaf.stalk p.1) Ω := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨b, c, hc, e⟩ := GlobalTheory.CompanionTheory.Ar.exists_frac_genMap ξ T.gen p z
    exact ⟨b, c, by rw [hmap, hmap, ← e, mul_div_cancel_right₀ _ hc]⟩
  let e : X.presheaf.stalk p.1 ≃+* (genMap ξ p).range :=
    RingEquiv.ofBijective (genMap ξ p).rangeRestrict
      ⟨fun u v h => hinj (congrArg Subtype.val h), (genMap ξ p).rangeRestrict_surjective⟩
  let emb : Algebra.adjoin ℤ (Set.range fun j => x j / x c) →+* (genMap ξ p).range :=
    (algebraMap (Algebra.adjoin ℤ (Set.range fun j => x j / x c)) Ω).codRestrict _
      fun b => (T.ring c hc b.1).1 b.2 p hp
  have hb : _root_.IsIntegral (X.presheaf.stalk p.1) a := by
    refine IsIntegral.map_of_comp_eq (e.symm.toRingHom.comp emb) (RingHom.id Ω) (RingHom.ext fun b => ?_) ha
    exact congrArg Subtype.val (e.apply_symm_apply (emb b))
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hb
  exact ⟨w, rfl⟩
end PositivityTheory.Xgn.SequenceRing
