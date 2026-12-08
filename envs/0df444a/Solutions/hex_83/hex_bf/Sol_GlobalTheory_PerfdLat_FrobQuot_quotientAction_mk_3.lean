-- Prove2me | solution 3 for GlobalTheory.PerfdLat.FrobQuot.quotientAction_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:51:28.861472+00:00
-- url     : https://prove2.me/submissions/ed01f0be-6eff-42d2-b3a3-39d471f93a02

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
theorem solution (r : ℕ) (a : S.R) (q : QQ D c r) : actP D c r (Ideal.Quotient.mk _ a) q = a • q := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold actP; try unfold Ideal.Quotient.mk; first | rfl | omega | ring | norm_num | simp_all | grind)
