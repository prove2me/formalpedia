-- Prove2me | solution 1 for Formalism.L2.Col.ookCst_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:55.204611+00:00
-- url     : https://prove2.me/submissions/0da00502-f865-466e-9514-f6733948b179

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_81.hex_0b.Thm_Formalism_L2_Col_ciCst_ok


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
variable {Ch}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (hCh : Ch.Ok) {SB : Finset (HeightOneSpectrum (𝓞 X.E))} (hSB : ∀ P ∈ SB, P ∈ Pr.vGs)
    (h4 : ∀ P ∈ SB, qOf P % 4 = 1) {mq : ℕ → SB → X.K} {A : ℕ} (hA : 1 ≤ A) : (ookCst Ch SB mq A).Ok where
  psi_add := (ciCst_ok hPr hCh hSB h4 (mq := mq)).psi_add
  psi_int := (ciCst_ok hPr hCh hSB h4 (mq := mq)).psi_int
  psi_ne := (ciCst_ok hPr hCh hSB h4 (mq := mq)).psi_ne
  D_pos _ := le_refl 1
  sq_sq := (ciCst_ok hPr hCh hSB h4 (mq := mq)).sq_sq
  M_pos := le_refl 1
  M_le_A := hA
  M_le_B := le_refl 1
  B_pos := le_refl 1
end Formalism.L2.Col
