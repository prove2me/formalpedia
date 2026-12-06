-- Prove2me | solution 2 for GlobalTheory.LvT.StabOrder.not_dvd_card_evGSD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:14.884174+00:00
-- url     : https://prove2.me/submissions/baf3ef96-ff37-4f9c-a9b4-e62bcad32db9

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_LvT_StabOrder_not_dvd_card_stabilizer_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}
variable {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 F.E))}
variable (sel : HeightOneSpectrum (𝓞 F.F) → HeightOneSpectrum (𝓞 F.E)) {S : Set ℕ} (mu : Tup F.F F.E F.K S)
  (cst : LocCst F (rowSG Pr sel mu)) (L : ChIdx F Pr R (QE sel (mu : Chr F.F F.E F.K)))
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime) (Cr : Chars F Pr R.m)
    (P : LevFam F.E F.K R.r Pr.vGs) (d : (evGSD W Cr sel mu P u).D) :
    ¬ Pr.T u ∣ Nat.card (MulAction.stabilizer (evGSD W Cr sel mu P u).G d) :=
  not_dvd_card_stabilizer_form hF hS u hT (Nat.sub_le _ _) _ d
end GlobalTheory.LvT.StabOrder
