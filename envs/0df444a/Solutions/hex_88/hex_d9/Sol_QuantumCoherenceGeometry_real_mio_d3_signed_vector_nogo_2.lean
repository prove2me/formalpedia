-- Prove2me | solution 2 for QuantumCoherenceGeometry.real_mio_d3_signed_vector_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:24:19.943208+00:00
-- url     : https://prove2.me/submissions/122d4634-21f2-408c-b124-f2a284d6ac3b

theorem solution (Z h12 h13 h23 : Int)
    (hm1 : 2 * (h12 + h13 + h23) ≤ Z)
    (hm2 : 2 * (-h12 - h13 + h23) ≤ Z)
    (hm3 : 2 * (-h12 + h13 - h23) ≤ Z)
    (hm4 : 2 * (h12 - h13 - h23) ≤ Z)
    (hp1 : 2 * (-h12 - h13 - h23) ≤ Z)
    (hp2 : 2 * (h12 + h13 - h23) ≤ Z)
    (hp3 : 2 * (h12 - h13 + h23) ≤ Z)
    (hp4 : 2 * (-h12 + h13 + h23) ≤ Z) :
    2 * (Int.natAbs h12 + Int.natAbs h13 + Int.natAbs h23 : Int) ≤ Z := by
  omega
