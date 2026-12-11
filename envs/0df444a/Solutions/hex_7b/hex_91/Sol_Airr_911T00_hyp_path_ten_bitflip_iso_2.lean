-- Prove2me | solution 2 for Airr_911T00.hyp_path_ten_bitflip_iso
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:50:14.400282+00:00
-- url     : https://prove2.me/submissions/cc884d0c-008c-42ed-b742-0f572fd4ba0a

theorem solution (w i : Nat) :
    (w + 1 + i) % 2 ≠ (w + i) % 2 := by
  omega
