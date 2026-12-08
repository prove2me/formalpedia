-- Prove2me | solution 3 for GroundTheory.Automorphic.Parabolic.elimGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:56.9697+00:00
-- url     : https://prove2.me/submissions/2a7f7cb8-1637-4420-8b93-43f526755843

import Mathlib
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
variable {F : Type*} [Field F] {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}
variable (β)
variable {β}
variable (β)
variable {β}
theorem solution (h : Matrix (Fin n) (Fin n) F) (a i k : Fin n) :
    (elimGL β h a : GL (Fin n) F) i k = (1 : Matrix (Fin n) (Fin n) F) i k - elimCol β h a i k := by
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
  | (try unfold elimCol; first | rfl | simp_all | ring | omega | grind | aesop)
