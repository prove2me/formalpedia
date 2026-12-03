-- Prove2me | solution 1 for Formalism.L2.Col.Primes.Ok.absNorm_piT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:33:28.737247+00:00
-- url     : https://prove2.me/submissions/c04187e7-e7b9-49e9-b089-5b0c6978d0ac

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_39.hex_8e.Thm_Formalism_L2_Col_Fields_absNorm_conjO
import Theorems.hex_7d.hex_4f.Thm_Formalism_L2_Col_Fields_absNorm_nat
import Theorems.hex_b1.hex_0d.Thm_Formalism_L2_Col_Fields_Ok_rankQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Primes
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col.Primes
namespace Ok
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) :
    Ideal.absNorm (Ideal.span {Pr.piT u}) = Pr.T u ^ X.f := by
  have hmul : Ideal.span {Pr.piT u} * Ideal.span {X.conjO (Pr.piT u)} =
      Ideal.span {((Pr.T u : ℕ) : 𝓞 X.E)} := by
    rw [Ideal.span_singleton_mul_span_singleton, hPr.piT_norm u]
  have h : Ideal.absNorm (Ideal.span {Pr.piT u} * Ideal.span {X.conjO (Pr.piT u)}) =
      Ideal.absNorm (Ideal.span {((Pr.T u : ℕ) : 𝓞 X.E)}) := by rw [hmul]
  rw [map_mul, Fields.absNorm_conjO X, Fields.absNorm_nat X, hX.rankQ] at h
  have h2 : Ideal.absNorm (Ideal.span {Pr.piT u}) ^ 2 = (Pr.T u ^ X.f) ^ 2 := by
    rw [sq, h]; ring
  exact Nat.pow_left_injective (by norm_num) h2
end Ok
end Formalism.L2.Col.Primes
