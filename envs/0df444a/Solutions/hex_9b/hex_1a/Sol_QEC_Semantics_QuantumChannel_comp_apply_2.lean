-- Prove2me | solution 2 for QEC.Semantics.QuantumChannel.comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:06:10.761771+00:00
-- url     : https://prove2.me/submissions/5f6bb8ea-7d6b-49bc-9810-264902c022bf

import Mathlib
import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped TensorProduct
open QEC.Semantics.QuantumChannel
variable {H K : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
theorem solution {L : Type u} [NormedAddCommGroup L] [InnerProductSpace Complex L]
    [FiniteQuantumSystem L] (Ψ : QuantumChannel K L) (Φ : QuantumChannel H K)
    (A : Operator H) : (comp Ψ Φ) A = Ψ (Φ A) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold comp; first | rfl | simp_all | ring | omega | grind | aesop)
