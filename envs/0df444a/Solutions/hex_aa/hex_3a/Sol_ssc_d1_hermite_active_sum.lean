-- Prove2me | solution 1 for ssc_d1_hermite_active_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:19.982974+00:00
-- url     : https://prove2.me/submissions/e4d773ef-0301-49b9-b904-ef81c9cbef71

import Definitions.hex_b0.hex_c7.Def_SscRecoveryTerms
namespace ActiveSumProof

private theorem restricted {K m : ℕ} (hm : m≤K) (f : ℕ → ℚ) :
    (Finset.univ.sum (fun i : Fin K => if i.val<m then f i.val else 0))=(Finset.range m).sum f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<m then f i else 0) K,←Finset.sum_filter]
  have sets : (Finset.range K).filter (fun i => i<m)=Finset.range m := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [sets]

end ActiveSumProof

theorem solution {a : ℕ} (b : Ssc.D1.Grid a) (u M p : ℕ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    Ssc.D1.RationalJet.recover u M p (Ssc.D1.centeredGridRep b) data =
      Ssc.D1.rationalResidue p ((Ssc.D1.RationalJet.activeTerms (a:=a) u h).sum
        (fun x => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val)) := by
  let h := (3*M+u-1)/u
  let K := h*u
  let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
  let nodes := (Finset.univ.erase (0:Ssc.D1.Grid a)).filter (fun t => 0<order t)
  let f := Ssc.D1.RationalJet.gridTerm b u M p data
  let row := fun t => (Finset.range (order t)).sum (f t)
  change Ssc.D1.rationalResidue p (nodes.sum row)=Ssc.D1.rationalResidue p _
  apply congrArg (Ssc.D1.rationalResidue p)
  symm
  unfold Ssc.D1.RationalJet.activeTerms
  rw [Finset.sum_filter,Fintype.sum_prod_type,←Fintype.sum_ite_mem nodes row]
  apply Finset.sum_congr rfl
  intro t _
  change (Finset.univ.sum (fun i : Fin K => if t≠0 ∧ i.val<order t then f t i.val else 0))=
    if t∈nodes then row t else 0
  by_cases zero : t=0
  · simp [nodes,zero]
  · have each := ActiveSumProof.restricted (K:=K) (m:=order t) (Nat.mul_le_mul_left h (Nat.sub_le ..)) (f t)
    simp only [zero,ne_eq,not_false_eq_true,true_and,each]
    by_cases pos : 0<order t
    · simp [nodes,zero,pos,row]
    · have empty : order t=0 := by omega
      simp [nodes,zero,empty,row]
