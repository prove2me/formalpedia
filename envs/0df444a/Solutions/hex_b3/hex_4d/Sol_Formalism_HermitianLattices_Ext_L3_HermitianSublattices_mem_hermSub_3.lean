-- Prove2me | solution 3 for Formalism.HermitianLattices.Ext.L3.HermitianSublattices.mem_hermSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:59.277276+00:00
-- url     : https://prove2.me/submissions/7e4e3f40-dc84-4d64-a996-6bb4aa08f480

import Mathlib
import Definitions.hex_79.hex_db.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFiberMulCardRange
import Definitions.hex_f5.hex_37.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardLiftMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.HermitianSublattices
open Matrix
variable {A A' : Type*} [CommRing A] [StarRing A] [CommRing A'] [StarRing A']
variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
theorem solution {J : Ideal A} {S : Matrix r r A} :
    S ∈ hermSub r J ↔ Sᴴ = S ∧ ∀ i j, S i j ∈ J := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
