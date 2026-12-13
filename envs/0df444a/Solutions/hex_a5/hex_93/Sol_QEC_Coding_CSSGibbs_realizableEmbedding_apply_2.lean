-- Prove2me | solution 2 for QEC.Coding.CSSGibbs.realizableEmbedding_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.095176+00:00
-- url     : https://prove2.me/submissions/9b569473-b4b6-44fc-a103-ab29b88b9605

import Mathlib
import Definitions.hex_58.hex_82.Def_QEC_Coding_CSS_GibbsSyndrome_Projectors
import Definitions.hex_c7.hex_b3.Def_QEC_Coding_CSS_GibbsSyndrome_Spectrum
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical PauliSymplectic StabilizerCode Semantics
open scoped BigOperators
variable {ι κP κQ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_ea4515a18e_14
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_ea4515a18e_15
theorem solution (s : Realizable P Q) :
    realizableEmbedding P Q s = joinSyndrome s.1.val s.2.val := by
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
  | (try unfold realizableEmbedding; try unfold joinSyndrome; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
