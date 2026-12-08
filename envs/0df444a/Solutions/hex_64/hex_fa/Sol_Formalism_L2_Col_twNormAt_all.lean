-- Prove2me | solution 1 for Formalism.L2.Col.twNormAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:39.214693+00:00
-- url     : https://prove2.me/submissions/f1fddf35-d5ee-4ee2-937b-65573fe054db

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Theorems.hex_cf.hex_35.Thm_Formalism_L2_Col_twBdd_one
import Theorems.hex_d7.hex_ea.Thm_P2M_Formalism_L2_Col_twNormAt_of__575a20a699aa
import Theorems.hex_92.hex_b6.Thm_Formalism_L2_Col_twSt_cand
import Theorems.hex_b4.hex_43.Thm_Formalism_L2_Col_twNF_one_zero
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
theorem _root_.solution {m2 : ℕ} (hN : TwNormDC Ch sel mu cst m2) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) :
    ∀ i, i < m2 → TwNormAt (Ch := Ch) (cst := cst) (twSt Ch sel mu cst m2 i)
  | 0, hi => twNormAt_of' hN hd hi fun _ P hP => ⟨twBdd_one 0 P.1, twNF_one_zero hP⟩
  | i + 1, hi => twNormAt_of' hN hd hi fun al P hP =>
      have H := twSt_cand (by omega) (solution hN hd i (by omega)) al P hP
      ⟨H.1, H.2.1⟩
end Formalism.L2.Col
