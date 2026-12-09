-- Prove2me | solution 1 for Formalism.L2.Col.twAn_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:01:19.170828+00:00
-- url     : https://prove2.me/submissions/98827a9e-3575-43ac-8ea7-94c6941bd65a

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] {q : E} (hq0 : q ≠ 0) {B i : ℕ} (h : i ≤ B) : q ^ (B - i) * ((q ^ B)⁻¹ * q ^ i) = 1 := by
  have e : q ^ B = q ^ (B - i) * q ^ i := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [e]
  field_simp
end Formalism.L2.Col
