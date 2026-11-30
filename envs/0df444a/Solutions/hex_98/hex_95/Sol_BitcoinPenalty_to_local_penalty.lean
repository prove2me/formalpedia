-- Prove2me | solution 1 for BitcoinPenalty.to_local_penalty
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-30T00:32:18.994494+00:00
-- url     : https://prove2.me/submissions/8de12eac-62b9-45e2-be73-e7b4fa0b5209

import Definitions.hex_3d.hex_fa.Def_BitcoinPenalty
import Theorems.hex_7e.hex_76.Thm_BitcoinToLocal_p2wsh_spend
import Theorems.hex_c5.hex_4f.Thm_BitcoinToLocal_csv_concrete
import Theorems.hex_fc.hex_09.Thm_BitcoinToLocal_lightning_delay
import Theorems.hex_3c.hex_dd.Thm_BitcoinToLocal_checkSequence_iff
import Theorems.hex_97.hex_fb.Thm_BitcoinHtlc_offered_p2wsh_spend
import Theorems.hex_08.hex_0c.Thm_BitcoinHtlc_received_p2wsh_spend
import Theorems.hex_28.hex_5f.Thm_BitcoinAnchors_offered_p2wsh_spend
import Theorems.hex_47.hex_eb.Thm_BitcoinAnchors_received_p2wsh_spend
import Theorems.hex_6a.hex_d7.Thm_BitcoinAnchors_to_remote_p2wsh_spend
import Theorems.hex_a5.hex_94.Thm_BitcoinAnchors_anchor_p2wsh_spend
import Theorems.hex_98.hex_d9.Thm_BitcoinAnchors_anchor_anyone_delay
import Theorems.hex_c0.hex_7a.Thm_BitcoinHtlcLocks_received_spend_height
import Theorems.hex_72.hex_00.Thm_BitcoinPenalty_to_local_penalty_sig

open BitcoinPenalty BitcoinToLocal BitcoinHtlc BitcoinAnchors BitcoinScript BitcoinSig BitcoinVerify

private theorem delay_natAbs (K : CommitmentKeys) (hK : WellFormed K) : K.toSelfDelay.natAbs < 2 ^ 32 := by
  have := hK.delayNonneg; have := hK.delayLt; omega

private theorem reverse_two (a b : BitcoinSer.Bytes) : [a, b].reverse = [b, a] := by simp

private theorem mem_two_le (a b : BitcoinSer.Bytes) (ha : a.length ≤ MAX_SCRIPT_ELEMENT_SIZE)
    (hb : b.length ≤ MAX_SCRIPT_ELEMENT_SIZE) : ∀ e ∈ [a, b], e.length ≤ MAX_SCRIPT_ELEMENT_SIZE := by
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact ha
  · exact hb

/-- A passing `OP_CHECKSEQUENCEVERIFY` under the concrete oracle, in transaction terms: version at
least 2, the disable bit clear, and `nSequence` at least the operand. -/
private theorem csv_tx (c : Ctx) (sc : BitcoinSer.Bytes) (delay : Int) (hcsv : c.flags.csv = true)
    (h0 : 0 ≤ delay) (h16 : delay < 2 ^ 16)
    (h : CsvPasses (scriptFlagsOf c.flags) (oracleOf c sc) delay) :
    2 ≤ c.tx.version ∧ inputSequence c.tx c.nIn &&& BitcoinSig.SEQUENCE_LOCKTIME_DISABLE_FLAG = 0 ∧
      delay.toNat ≤ inputSequence c.tx c.nIn := by
  have hcs : checkSequence c.tx c.nIn delay = true :=
    (BitcoinToLocal.csv_concrete (scriptFlagsOf c.flags) (sigFlagsOf c.flags) c.tx c.nIn c.amount .witnessV0 sc delay
      hcsv h0 h16).1 h
  have := (BitcoinToLocal.checkSequence_iff c.tx c.nIn delay h0 h16).1 hcs
  exact ⟨this.1, this.2.1, Nat.le_trans this.2.2.2 Nat.and_le_left⟩

/-- **`to_local` penalty.** Under `HoldsRevocation` there is a witness `<revocation_sig> 1 <script>`
that `verifyScript` accepts, in any spending context. -/
theorem solution (tap : BitcoinVerify.TaprootHandler) (c : BitcoinVerify.Ctx)
    (hf : c.flags.witness = true) (K : BitcoinPenalty.CommitmentKeys) (hK : BitcoinPenalty.WellFormed K)
    (hh : BitcoinScript.castToBool (BitcoinSer.sha256 (BitcoinPenalty.toLocalBytes K)) = true)
    (hR : BitcoinPenalty.HoldsRevocation (BitcoinPenalty.oracleOf c (BitcoinPenalty.toLocalBytes K)) K) :
    ∃ sigR, BitcoinVerify.verifyScript tap c [] (BitcoinPenalty.p2wshOf (BitcoinPenalty.toLocalBytes K))
      (BitcoinPenalty.toLocalPenaltyWitness K sigR) = true := by
  obtain ⟨⟨sigR, hlen, hsig⟩, _⟩ := hR
  exact ⟨sigR, BitcoinPenalty.to_local_penalty_sig tap c hf K hK hh sigR hlen hsig⟩
