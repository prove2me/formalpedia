-- Prove2me | solution 1 for Formalism.L2.Col.twSt_cand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:02.836437+00:00
-- url     : https://prove2.me/submissions/5c0e66cb-49fe-4b71-a32c-802d73b6b0a0

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_8f.hex_5b.Thm_Formalism_L2_Col_twNext_spec
import Theorems.hex_66.hex_0b.Thm_Formalism_L2_Col_twSt_succ_le
import Theorems.hex_ad.hex_48.Thm_Formalism_L2_Col_tw_mem_QOff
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical
variable {Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution {m2 i : ℕ} (hi : i + 1 ≤ m2) (hN : TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i))
    (b : (twSt Ch sel mu cst m2 (i + 1)).β) (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs) :
    TwBdd (Pr := Pr) (i + 1) P.1 ((twSt Ch sel mu cst m2 (i + 1)).h b P) ∧
      TwNF (Pr := Pr) (i + 1) P.1 ((twSt Ch sel mu cst m2 (i + 1)).h b P) ∧
      (∃ al : (twSt Ch sel mu cst m2 i).β, FiniteSumNonzeroLargeDepth Ch sel mu cst i P ((twSt Ch sel mu cst m2 i).h al P) ((twSt Ch sel mu cst m2 (i + 1)).h b P)) ∧
      prCat (Pr := Pr) cst.sharp (i + 1) P.1 ((twSt Ch sel mu cst m2 (i + 1)).h b P) ≤ GLint X.E (R.N (i + 1)) P.1 := by
  revert b
  rw [twSt_succ_le Ch sel mu cst hi]
  intro b
  obtain ⟨-, ⟨hb, al, hal⟩, hnf, hint⟩ := twNext_spec hN b ⟨P.1, tw_mem_QOff hP⟩
  exact ⟨hb, hnf, ⟨al, hal⟩, hint⟩
end Formalism.L2.Col
