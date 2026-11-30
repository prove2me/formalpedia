-- Prove2me | solution 1 for GlobalTheory.SkewPairingCmp.exists_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:07:07.484428+00:00
-- url     : https://prove2.me/submissions/9fd3ff96-90b6-42e1-b514-a7f532130061

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_77.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivOfAdjointSkewPairings
import Theorems.hex_80.hex_b7.Thm_GlobalTheory_SkewPairingCmp_ext_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.SkewPairingCmp
namespace GlobalTheory.SkewPairingCmp
theorem _root_.solution {M : Type} [AddCommGroup M] [Finite M] {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] (B : M → M → kˣ)
    (hadd : ∀ x x' y, B (x + x') y = B x y * B x' y) (hsk : ∀ x y, B x y * B y x = 1)
    (hnd : ∀ x, (∀ y, B x y = 1) → x = 0) (f : M → kˣ) (hf : ∀ x x', f (x + x') = f x * f x') :
    ∃ z, ∀ x, f x = B x z := by
  let φ : M → (Multiplicative M →* kˣ) := fun y =>
    MonoidHom.mk' (fun x => B x.toAdd y) (fun a b => hadd _ _ _)
  have hinj : Function.Injective φ := fun y y' h =>
    ext_right B hadd hsk hnd fun x => DFunLike.congr_fun h (Multiplicative.ofAdd x)
  haveI : NeZero (Monoid.exponent (Multiplicative M)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hcard : Nat.card (Multiplicative M →* kˣ) = Nat.card (Multiplicative M) :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative M) k
  have hpos : 0 < Nat.card (Multiplicative M) := Nat.card_pos
  haveI : Finite (Multiplicative M →* kˣ) := Nat.finite_of_card_ne_zero (by omega)
  have hbij : Function.Bijective φ :=
    hinj.bijective_of_nat_card_le (by rw [hcard]; exact le_of_eq rfl)
  obtain ⟨z, hz⟩ := hbij.2 (MonoidHom.mk' (fun x => f x.toAdd) (fun a b => hf _ _))
  exact ⟨z, fun x => (DFunLike.congr_fun hz (Multiplicative.ofAdd x)).symm⟩
end GlobalTheory.SkewPairingCmp
