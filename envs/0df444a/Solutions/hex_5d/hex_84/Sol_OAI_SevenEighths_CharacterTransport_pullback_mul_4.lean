-- Prove2me | solution 4 for OAI.SevenEighths.CharacterTransport.pullback_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:53:19.750136+00:00
-- url     : https://prove2.me/submissions/f322a87b-e53f-45c9-b3c0-a74c22045c08

import Definitions.hex_62.hex_98.Def_OAI_NumberTheory_DirichletL_FiniteConductor
import Definitions.hex_68.hex_cd.Def_OAI_NumberTheory_DirichletL_CharacterTransport
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.CharacterTransport
open SevenEighths.FiniteFourier
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
theorem solution (e : R ≃+* S) (χ ψ : MulChar S ℂ) :
    pullback e (χ * ψ) = pullback e χ * pullback e ψ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pullback; first | rfl | ring | abel | norm_num | simp_all | grind)
