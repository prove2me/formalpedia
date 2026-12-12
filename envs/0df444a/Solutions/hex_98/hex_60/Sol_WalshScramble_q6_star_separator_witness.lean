-- Prove2me | solution 1 for WalshScramble.q6_star_separator_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:41:50.068483+00:00
-- url     : https://prove2.me/submissions/9eef85ef-9d01-488b-bfad-d38a17d50930

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution : checkQ6Star = true := by decide
