-- Prove2me | solution 1 for Formalism.L2.Col.glc_charP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:40:39.418491+00:00
-- url     : https://prove2.me/submissions/f61fd5d0-d813-4c9d-bad3-01847ba5c28a

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (kv)
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (hCh : Ch.Ok)
include hPr
namespace Formalism.L2.Col
theorem _root_.solution (i : Fin 2) {w : Pl X.E} (hw : w ∈ Pr.vG i) : CharP (kP w) (Pr.g i) := by
  have : Nontrivial (kP w) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  rw [CharP.charP_iff_prime_eq_zero (hPr.g_prime i)]
  have h1 : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 X.E) ∈ w.asIdeal := Ideal.absNorm_mem _
  rw [hPr.vG_norm i w hw] at h1
  have := Ideal.Quotient.eq_zero_iff_mem.2 h1
  rwa [map_natCast] at this
end Formalism.L2.Col
