-- Prove2me | solution 1 for ssc_d1_packet_choice_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:27.157629+00:00
-- url     : https://prove2.me/submissions/499429e9-b714-425b-a78b-177c64cae277

import Definitions.hex_c4.hex_69.Def_SscPacketWords


theorem solution {R : Type} [CommSemiring R] {m : ℕ} (rows : List (R × (Fin m→R))) (target : Fin m→ℕ) :
    (∑ choice : Fin rows.length→Fin (m+1), Ssc.D1.packetChoice rows target choice)=Ssc.D1.packetCoeff rows target := by
  induction rows generalizing target with
  | nil =>
    change (∑ pick : Fin 0→Fin (m+1), Ssc.D1.packetChoice [] target pick)=_
    rw [Fintype.sum_unique]
    simp [Ssc.D1.packetChoice,Ssc.D1.packetCoeff]
  | cons row rows ih =>
    let cons := Fin.consEquiv (fun _ : Fin (rows.length+1)=>Fin (m+1))
    have split := cons.sum_comp (fun pick=>Ssc.D1.packetChoice (row::rows) target pick)
    rw [Fintype.sum_prod_type,Fin.sum_univ_succ] at split
    refine split.symm.trans ?_
    change (∑ tail, Ssc.D1.packetChoice (row::rows) target (Fin.cons 0 tail))+
      (∑ i : Fin m, ∑ tail, Ssc.D1.packetChoice (row::rows) target (Fin.cons i.succ tail))=_
    simp only [Ssc.D1.packetChoice,Fin.cons_zero,Fin.cons_succ,Fin.cases_zero,Fin.cases_succ,Ssc.D1.packetCoeff]
    rw [←Finset.mul_sum,ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : target i=0
    · simp [h]
    · simp only [h,if_false]
      rw [←Finset.mul_sum,ih]
