-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.exists_toRowG_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:52.912597+00:00
-- url     : https://prove2.me/submissions/43f333d2-81bd-45bb-b1cc-676acc9b23fb

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_Mem_Col2_exists_redFG_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable (P : LevFam X.E X.K R.r Pr.vGs)
variable (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
include hd
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (a : FormG (rowTy Ch sel mu P).inv) (p q : XPt Pr R sel mu) (h : a • toRow sel mu p = toRow sel mu q) :
    ∃ g : FrmG (rowTyG Ch P) (levQX R sel mu), toRowG Ch sel mu P g = a ∧ g • p = q := exists_redFG_smul _ _ hd a p q h
end GlobalTheory.Mem.Col2
