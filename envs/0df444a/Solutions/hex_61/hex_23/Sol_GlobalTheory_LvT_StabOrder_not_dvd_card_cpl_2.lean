-- Prove2me | solution 2 for GlobalTheory.LvT.StabOrder.not_dvd_card_cpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:27:45.117977+00:00
-- url     : https://prove2.me/submissions/e6874c28-8df3-42d3-b0d0-7f6948ee8ab4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_a8.hex_03.Thm_GlobalTheory_LvT_StabOrder_rank_le
import Theorems.hex_3b.hex_cd.Thm_GlobalTheory_LvT_StabOrder_pairStab_le
import Theorems.hex_10.hex_fb.Thm_GlobalTheory_LvT_StabOrder_not_dvd_card_frm
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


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
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime) {m2 : ℕ} (hm : m2 + 1 ≤ R.m)
    (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b) (p : (ybCpl W sel mu cst L u m2 b hY).Pts) :
    ¬ Pr.T u ∣ Nat.card (pairStab (ybCpl W sel mu cst L u m2 b hY) p) :=
  not_dvd_card_frm hF hS u hT (rank_le R hm) (L.levG (m2 + 1) b) (L.levQ (m2 + 1) b) p.1.1
    (pairStab (ybCpl W sel mu cst L u m2 b hY) p).subtype Subtype.val_injective fun g => pairStab_le _ p g.2
end GlobalTheory.LvT.StabOrder
