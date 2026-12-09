-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.retained_register_spectator_injection
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:36.661957+00:00
-- url     : https://prove2.me/submissions/4a43d854-d98b-43cd-adcc-d5b830101ecb

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem solution {T : Type*} {m p d o : ℕ}
    (post : Fin p ↪ Fin m) (inactive : Fin d ↪ Fin m) (place : Fin o ↪ Fin m)
    (hpost : ∀ i, post i ∉ Set.range place) (hinactive : ∀ i, inactive i ∉ Set.range place)
    (input : T ↪ Qubits p) (decode : Equiv.Perm (Qubits p))
    (out : T → Qubits d → Qubits m)
    (hP : ∀ t z, out t z ∘ post = decode (input t))
    (hD : ∀ t z, out t z ∘ inactive = z) :
    ∃ embed : T × Qubits d ↪ ({i : Fin m // i ∉ Set.range place} → Bool),
      ∀ t z i, embed (t,z) i = out t z i.1 := by
  let f (z : T × Qubits d) (i : {i : Fin m // i ∉ Set.range place}) := out z.1 z.2 i.1
  refine ⟨⟨f,?_⟩,fun _ _ _ => rfl⟩
  rintro ⟨s,v⟩ ⟨t,w⟩ h
  have E₁ : out s v ∘ post = out t w ∘ post :=
    funext (fun i => congrFun h ⟨post i,hpost i⟩)
  have E₂ : out s v ∘ inactive = out t w ∘ inactive :=
    funext (fun i => congrFun h ⟨inactive i,hinactive i⟩)
  rw [hP,hP] at E₁
  rw [hD,hD] at E₂
  exact Prod.ext (input.injective (decode.injective E₁)) E₂
