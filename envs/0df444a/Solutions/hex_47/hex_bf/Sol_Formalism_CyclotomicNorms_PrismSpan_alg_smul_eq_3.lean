-- Prove2me | solution 3 for Formalism.CyclotomicNorms.PrismSpan.alg_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:10.096142+00:00
-- url     : https://prove2.me/submissions/e61c82c9-65f2-4551-9603-d788466bf152

import Definitions.hex_92.hex_fa.Def_Formalism_CyclotomicNorms_StatementA
import Definitions.hex_fa.hex_da.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_SpanQuadraticOfImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open Formalism Formalism.CyclotomicNorms
open Formalism.CyclotomicNorms.PrismSpan
variable {k G : Type} [Field k] [Group G] {a : ℕ} {W : Fin a → Type}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable (ρ : ∀ i, Representation k G (W i))
theorem solution (c : k) (m : ∀ i, W i) : (algebraMap k (alg ρ) c) • m = c • m := by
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
  | (try unfold algebraMap; try unfold alg; first | rfl | ring | abel | norm_num | simp_all | grind)
