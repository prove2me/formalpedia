-- Prove2me | solution 1 for ssc_d1_packet_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.428811+00:00
-- url     : https://prove2.me/submissions/ff4fc5fe-881f-43b8-b8f6-f670dfb1ff61

import Definitions.hex_88.hex_f0.Def_SscPacketEntry


theorem solution {σ R : Type} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    (rows : List (R × (σ → R))) (target : σ →₀ ℕ) :
    Ssc.D1.packetCoeff rows target = ((rows.map Ssc.D1.affineRow).prod).coeff target := by
  classical
  induction rows generalizing target with
  | nil =>
    have test : (∀ z, target z=0) ↔ 0=target := by
      constructor
      · intro h
        exact (Finsupp.ext h).symm
      · rintro rfl z
        rfl
    simp [Ssc.D1.packetCoeff,MvPolynomial.coeff_one,test]
  | cons a rows ih =>
    simp only [Ssc.D1.packetCoeff,List.map_cons,List.prod_cons,Ssc.D1.affineRow,
      add_mul,Finset.sum_mul,MvPolynomial.coeff_add,MvPolynomial.coeff_sum,
      mul_assoc,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_mul']
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : target z=0
    · simp [hz,Finsupp.mem_support_iff]
    · have drop : (fun w => if w=z then target w-1 else target w) =
          ((target-Finsupp.single z 1 : σ →₀ ℕ) : σ → ℕ) := by
        funext w
        by_cases hw : w=z
        · simp [hw,Finsupp.tsub_apply]
        · simp [hw,Finsupp.tsub_apply]
      rw [if_neg hz,if_pos (Finsupp.mem_support_iff.mpr hz),drop,ih]
