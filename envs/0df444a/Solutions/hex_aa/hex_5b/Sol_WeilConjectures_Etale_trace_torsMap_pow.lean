-- Prove2me | solution 1 for WeilConjectures.Etale.trace_torsMap_pow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:25:12.175046+00:00
-- url     : https://prove2.me/submissions/bbebe9ec-4c22-4960-b2d9-ae0689efb7ef

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
import Definitions.hex_94.hex_42.Def_WeilConjectures_Etale_TateMatrix
set_option autoImplicit false

section

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

theorem _root_.solution (φ : A →+ A) (ν m : ℕ) :
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)))
        ((WeilConjectures.Etale.torsMap φ _).toZModLinearMap (ℓ ^ (ν + 1)) ^ m) =
      PadicInt.toZModPow (ν + 1) ((WeilConjectures.Etale.tateMatrix hdiv hcard φ) ^ m).trace := by
  set e := WeilConjectures.Etale.tateLinEquiv hdiv hcard (r := r) ν
  set Mν := (WeilConjectures.Etale.tateMatrix hdiv hcard φ).map (PadicInt.toZModPow (ν + 1))
  have hconj : e.conj ((WeilConjectures.Etale.torsMap φ _).toZModLinearMap (ℓ ^ (ν + 1))) = Matrix.toLin' Mν := by
    apply LinearMap.ext
    intro v
    rw [LinearEquiv.conj_apply, Matrix.toLin'_apply]
    change WeilConjectures.Etale.tateEquiv hdiv hcard ν (WeilConjectures.Etale.torsMap φ _ ((WeilConjectures.Etale.tateEquiv hdiv hcard ν).symm v)) = _
    rw [WeilConjectures.Etale.tateEquiv_torsMap, AddEquiv.apply_symm_apply]
  have hpow : ∀ g : Module.End (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))),
      e.conj (g ^ m) = (e.conj g) ^ m := fun g ↦ by
    apply LinearMap.ext
    intro v
    induction m generalizing v with
    | zero => simp [LinearEquiv.conj_apply]
    | succ m ih =>
      rw [pow_succ' g m, pow_succ' (e.conj g) m, Module.End.mul_apply, ← ih]
      simp [LinearEquiv.conj_apply]
  rw [← LinearMap.trace_conj' _ e, hpow, hconj, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq,
    AddMonoidHom.map_trace]
  congr 1
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]

end WeilConjectures.Etale

end

end
