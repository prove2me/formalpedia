-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm1_block_tree_order_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:47:11.658863+00:00
-- url     : https://prove2.me/submissions/76946d09-0283-418a-9a15-ce05148fa393

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (m : Nat) (bs : List Nat) :
    blockTreeOrder (m :: bs) = (m - 1) + blockTreeOrder bs := rfl
