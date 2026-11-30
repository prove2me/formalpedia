-- Prove2me | solution 1 for BitcoinHtlcLocks.presigned_timeout_height
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-29T20:21:36.360537+00:00
-- url     : https://prove2.me/submissions/90503c47-565f-4ccd-8d6b-839555a473cf

import Definitions.hex_ee.hex_56.Def_BitcoinHtlcLocks
import Theorems.hex_08.hex_0c.Thm_BitcoinHtlc_received_p2wsh_spend
import Theorems.hex_22.hex_95.Thm_BitcoinHtlc_cltv_concrete
import Theorems.hex_6a.hex_36.Thm_BitcoinHtlc_checkLockTime_iff
import Theorems.hex_fd.hex_49.Thm_BitcoinHtlcLocks_isFinalTx_height

open BitcoinHtlcLocks BitcoinVerify BitcoinHtlc
open BitcoinScript hiding Bytes Byte

/-- A pre-signed HTLC-timeout transaction (lock time = the expiry, a block height; the HTLC input
not final) is accepted in a block only above the expiry height. -/
theorem solution (tx : BitcoinSer.Tx) (expiry height : Nat) (blockTime : Int)
    (hexp : 0 < expiry ∧ expiry < BitcoinBlockV2.LOCKTIME_THRESHOLD) (htx : tx.nLockTime = expiry)
    (i : Nat) (hi : i < tx.vin.length)
    (hseq : (tx.vin.getD i ⟨⟨[], 0⟩, [], 0, []⟩).nSequence ≠ BitcoinBlockV2.SEQUENCE_FINAL)
    (hfinal : BitcoinBlockV2.isFinalTx tx height blockTime = true) : expiry < height := by
  have := (BitcoinHtlcLocks.isFinalTx_height tx height blockTime ⟨by omega, by omega⟩ i hi hseq).1 hfinal
  omega
