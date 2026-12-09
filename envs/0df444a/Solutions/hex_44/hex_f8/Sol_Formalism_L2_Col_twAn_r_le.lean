-- Prove2me | solution 1 for Formalism.L2.Col.twAn_r_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:28.446485+00:00
-- url     : https://prove2.me/submissions/b523ef9e-c40e-4e6e-93c7-01f9035b0499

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
theorem _root_.solution {i : ℕ} (hi : i + 1 ≤ R.m) : R.r ≤ R.N i + cOf R i := by
  unfold Ranks.r Ranks.N cOf
  have : i * (R.t + 1) = i * R.t + i := by ring
  omega
end Formalism.L2.Col
