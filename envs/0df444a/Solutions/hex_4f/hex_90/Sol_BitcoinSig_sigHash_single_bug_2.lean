-- Prove2me | solution 2 for BitcoinSig.sigHash_single_bug
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-10-26T16:56:14.223375+00:00
-- url     : https://prove2.me/submissions/8705f654-94e0-4bc6-a173-7cd664d54328

import Definitions.hex_5b.hex_61.Def_BitcoinSig
import Theorems.hex_bf.hex_63.Thm_BitcoinScript_p2pkh_correct

open BitcoinSig BitcoinSer

/-- With `SIGHASH_SINGLE` and no output at the input's index, the legacy sighash is `uint256::ONE`. -/
theorem solution (scriptCode : Bytes) (tx : Tx) (nIn hashType : Nat)
    (h1 : hashType &&& 0x1f = BitcoinSig.SIGHASH_SINGLE) (h2 : tx.vout.length ≤ nIn) :
    BitcoinSig.sigHashLegacy scriptCode tx nIn hashType = BitcoinSig.uint256One := by
  unfold sigHashLegacy
  rw [if_pos ⟨h1, h2⟩]
