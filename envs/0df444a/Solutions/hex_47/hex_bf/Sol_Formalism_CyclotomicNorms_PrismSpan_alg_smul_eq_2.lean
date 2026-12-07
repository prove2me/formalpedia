-- Prove2me | solution 2 for Formalism.CyclotomicNorms.PrismSpan.alg_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:04.222967+00:00
-- url     : https://prove2.me/submissions/7dfa87e1-03a3-4238-ac44-5166e25079c9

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
