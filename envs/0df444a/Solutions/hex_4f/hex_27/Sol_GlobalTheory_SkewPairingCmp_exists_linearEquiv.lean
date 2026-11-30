-- Prove2me | solution 1 for GlobalTheory.SkewPairingCmp.exists_linearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:12:19.803576+00:00
-- url     : https://prove2.me/submissions/e04fd5ea-66f9-4ca0-8b2d-50aa041bf9f6

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_77.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivOfAdjointSkewPairings
import Theorems.hex_18.hex_36.Thm_GlobalTheory_SkewPairingCmp_map_add_right
import Theorems.hex_8e.hex_5b.Thm_GlobalTheory_SkewPairingCmp_map_zero_left
import Theorems.hex_01.hex_a0.Thm_GlobalTheory_SkewPairingCmp_map_zero_right
import Theorems.hex_80.hex_b7.Thm_GlobalTheory_SkewPairingCmp_ext_right
import Theorems.hex_be.hex_32.Thm_GlobalTheory_SkewPairingCmp_exists_repr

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
theorem _root_.solution : ∀ (O : Type) [Ring O] (st : O → O) (M : Type) [AddCommGroup M] [Module O M] [Finite M] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (B E : M → M → kˣ) (e : O), (∀ c, st (st c) = c) → (∀ c, e * c = c * e) → (∀ c, st e * c = c * st e) → (∀ x : M, e • x + st e • x = x) → (∀ x : M, e • st e • x = 0) → (∀ x x' y, B (x + x') y = B x y * B x' y) → (∀ x y, B x y * B y x = 1) → (∀ (c : O) x y, B (c • x) y = B x (st c • y)) → (∀ x, (∀ y, B x y = 1) → x = 0) → (∀ x x' y, E (x + x') y = E x y * E x' y) → (∀ x y, E x y * E y x = 1) → (∀ (c : O) x y, E (c • x) y = E x (st c • y)) → (∀ x, (∀ y, E x y = 1) → x = 0) → ∃ g : M ≃ₗ[O] M, ∀ x y, B (g x) (g y) = E x y := by
  intro O _ st M _ _ _ k _ _ _ B E e hst hce hcs hsum hzero Badd Bsk Badj Bnd Eadd Esk Eadj End
  choose h hh using fun y => exists_repr B Badd Bsk Bnd (fun x => E x y) (fun x x' => Eadd x x' y)
  have hh : ∀ x y, E x y = B x (h y) := fun x y => hh y x
  have hadd : ∀ y y', h (y + y') = h y + h y' := fun y y' =>
    ext_right B Badd Bsk Bnd fun x => by
      rw [← hh, map_add_right B Badd Bsk, map_add_right E Eadd Esk, hh, hh]
  have hsmul : ∀ (c : O) y, h (c • y) = c • h y := fun c y =>
    ext_right B Badd Bsk Bnd fun x => by
      have h1 := Eadj (st c) x y
      have h2 := Badj (st c) x (h y)
      rw [hst] at h1 h2
      rw [← hh, ← h1, ← h2, hh]
  have hzero' : ∀ x : M, st e • e • x = 0 := fun x => by
    rw [smul_smul, ← hce, ← smul_smul, hzero]
  have hss : ∀ x : M, st e • st e • x = st e • x := fun x => by
    have := hsum (st e • x)
    rwa [hzero, zero_add] at this
  have hee : ∀ x : M, e • e • x = e • x := fun x => by
    have := hsum (e • x)
    rwa [hzero', add_zero] at this
  let g : M →ₗ[O] M :=
    { toFun := fun x => e • x + st e • h x
      map_add' := fun x y => by rw [hadd, smul_add, smul_add]; abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, hsmul, smul_add, smul_smul, hce c, hcs c] }
  have hg : ∀ x y, B (g x) (g y) = E x y := fun x y => by
    change B (e • x + st e • h x) (e • y + st e • h y) = E x y
    have h1 : B (e • x) (e • y) = 1 := by rw [Badj, hzero', map_zero_right B Badd Bsk]
    have h4 : B (st e • h x) (st e • h y) = 1 := by
      rw [Badj, hst, hzero, map_zero_right B Badd Bsk]
    have h2 : B (e • x) (st e • h y) = E x (st e • y) := by
      rw [Badj, hss, ← hsmul, ← hh]
    have h3 : B (st e • h x) (e • y) = E x (e • y) := by
      have a1 := Bsk (e • y) (st e • h x)
      have a2 := Esk (e • y) (st e • x)
      rw [Eadj (st e), hst, hee, hh (e • y), hsmul] at a2
      exact mul_left_cancel (a1.trans a2.symm)
    rw [Badd, map_add_right B Badd Bsk, map_add_right B Badd Bsk, h1, h2, h3, h4, _root_.one_mul,
      _root_.mul_one, _root_.mul_comm, ← map_add_right E Eadd Esk, hsum]
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx =>
    End x fun y => by rw [← hg, hx, map_zero_left B Badd]
  exact ⟨LinearEquiv.ofBijective g ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hg⟩
end GlobalTheory.SkewPairingCmp
