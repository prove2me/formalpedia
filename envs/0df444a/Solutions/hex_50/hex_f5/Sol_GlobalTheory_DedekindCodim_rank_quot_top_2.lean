-- Prove2me | solution 2 for GlobalTheory.DedekindCodim.rank_quot_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:08.164358+00:00
-- url     : https://prove2.me/submissions/0147e57d-f9bf-4f97-9df1-894c8986bb21

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodim
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
theorem solution : Module.rank k (A ⧸ (⊤ : Ideal A)) = 0 := by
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
