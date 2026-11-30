-- Prove2me | solution 1 for FirstPassageLinearTransport.card_terminalOddUpperShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:08:07.842795+00:00
-- url     : https://prove2.me/submissions/6085d3c4-4dca-4793-a836-7d0a5b7d4882

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
import Theorems.hex_12.hex_6c.Thm_FirstPassageLinearTransport_oddCount_eq_of_modEq
import Theorems.hex_c5.hex_b7.Thm_FirstPassageLinearTransport_card_terminalOddUpperResidues
import Theorems.hex_d7.hex_5b.Thm_FirstPassageLinearTransport_ballotWordValue_cons
import Theorems.hex_85.hex_1d.Thm_FirstPassageLinearTransport_ballotWordValue_scale
import Theorems.hex_55.hex_13.Thm_FirstPassageLinearTransport_ballotWordValue_zero
import Theorems.hex_34.hex_01.Thm_FirstPassageLinearTransport_boolParityCode_eq_word
import Theorems.hex_ba.hex_43.Thm_FirstPassageLinearTransport_bootstrapC_zero
import Theorems.hex_9f.hex_ee.Thm_FirstPassageLinearTransport_bootstrapD_zero
import Theorems.hex_20.hex_fe.Thm_FirstPassageLinearTransport_bootstrapSet_zero
import Theorems.hex_97.hex_94.Thm_FirstPassageLinearTransport_card_boolSupport_cons
import Theorems.hex_77.hex_e6.Thm_FirstPassageLinearTransport_card_dyadicShell_filter_mod_mem
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_b0.hex_04.Thm_FirstPassageLinearTransport_mem_prefixBad
import Theorems.hex_ad.hex_12.Thm_FirstPassageLinearTransport_mem_taggedFiber
import Theorems.hex_ed.hex_2f.Thm_FirstPassageLinearTransport_mem_transportedSources
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
import Theorems.hex_60.hex_2d.Thm_FirstPassageLinearTransport_stageClock_zero
import Theorems.hex_2d.hex_0f.Thm_FirstPassageLinearTransport_stageOrbit_zero
import Theorems.hex_7b.hex_91.Thm_FirstPassageLinearTransport_stoppedBallotValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_cons
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_scale
attribute [local simp] FirstPassageLinearTransport.ballotWordValue_zero
attribute [local simp] FirstPassageLinearTransport.boolParityCode_eq_word
attribute [local simp] FirstPassageLinearTransport.bootstrapC_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapD_zero
attribute [local simp] FirstPassageLinearTransport.bootstrapSet_zero
attribute [local simp] FirstPassageLinearTransport.card_boolSupport_cons
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.mem_prefixBad
attribute [local simp] FirstPassageLinearTransport.mem_taggedFiber
attribute [local simp] FirstPassageLinearTransport.mem_transportedSources
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero
attribute [local simp] FirstPassageLinearTransport.stageClock_zero
attribute [local simp] FirstPassageLinearTransport.stageOrbit_zero
attribute [local simp] FirstPassageLinearTransport.stoppedBallotValue_cons



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution {m k : ℕ} (hk : k ≤ m) :
    (terminalOddUpperShell m k).card = binomialUpperTail m k := by
  classical
  have heq :
      terminalOddUpperShell m k =
        (dyadicShell m).filter
          (fun n =>
            (⟨n % (2 ^ m), Nat.mod_lt _ (pow_pos (by omega) _)⟩ :
              Fin (2 ^ m)) ∈ terminalOddUpperResidues m k) := by
    ext n
    simp only [terminalOddUpperShell, terminalOddUpperResidues,
      Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro _hn
    have hmod : n % 2 ^ m ≡ n [MOD 2 ^ m] := by
      show n % 2 ^ m % 2 ^ m = n % 2 ^ m
      exact Nat.mod_mod _ _
    rw [oddCount_eq_of_modEq hmod]
  rw [heq, card_dyadicShell_filter_mod_mem,
    card_terminalOddUpperResidues hk]
end FirstPassageLinearTransport
