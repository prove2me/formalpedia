-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.ybSet_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:59:36.90392+00:00
-- url     : https://prove2.me/submissions/49bb7313-c600-43b7-9d55-df50c75d5015

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts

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
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {n : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E n)) : (ybSet sel mu cst N).Nonempty :=
  ⟨_, 0, zero_mem _, rfl⟩
end Formalism.L2.Col.ChainCounts
