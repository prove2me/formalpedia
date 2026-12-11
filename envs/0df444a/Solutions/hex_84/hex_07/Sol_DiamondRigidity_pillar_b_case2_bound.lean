-- Prove2me | solution 1 for DiamondRigidity.pillar_b_case2_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:39:34.837007+00:00
-- url     : https://prove2.me/submissions/e19d3dfd-0d61-4a1f-a7f0-9b44ad5e836d

theorem solution (n w t c_hit a_in x_ext f1_plus_a fsize : Nat)
    (hf1a : f1_plus_a + w ≥ n + 1)
    (hchit_le : c_hit ≤ t)
    (hain_le : a_in ≤ 1)
    (hx1 : x_ext ≥ 1)
    (hx2 : c_hit = t → x_ext ≥ 2)
    (hf : fsize + c_hit + a_in ≥ f1_plus_a + w + t + x_ext) :
    fsize ≥ n + 2 := by omega
