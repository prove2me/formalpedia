-- Prove2me | solution 1 for ssc_d1_scheduled_output
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:37.445674+00:00
-- url     : https://prove2.me/submissions/57bd5776-2bd2-4d6d-b4f4-b728f3d107c7

import Definitions.hex_38.hex_bb.Def_SscTreeCalls
import Theorems.hex_36.hex_d3.Thm_ssc_d1_recursive_schedule
import Theorems.hex_48.hex_f0.Thm_ssc_d1_tree_invariants
import Theorems.hex_f8.hex_34.Thm_ssc_d1_recursive_output
import Theorems.hex_b9.hex_90.Thm_ssc_d1_extension_polynomial


theorem solution (C b : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I), s₀≤I.s → Ssc.D1.Admissible C b I →
      ∃ (f : Polynomial ℤ) (mon : f.Monic), f.natDegree=Ssc.D1.extensionDegree C I.s ∧
        Irreducible (f.map (Int.castRingHom (ZMod 2))) ∧ (∀ i, f.coeff i=0 ∨ f.coeff i=1) ∧
        2^f.natDegree<2*(2*(C*I.s)*(I.s+1)+1) ∧ Ssc.D1.treeOutput I entry mon=Ssc.D1.record I (Ssc.D1.value I entry) ∧
        ∀ d G p, Ssc.D1.TreeCall mon I entry d G p →
          G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges*8^d≤C*I.s ∧ 0<p ∧ G.left+G.right≤I.left+I.right+3*(C*I.s)*d ∧
          (G.edges≤Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s) → Ssc.D1.choosePlacement I.s d G=none) ∧
          (Ssc.D1.leafThreshold I.s (Nat.clog 2 I.s)<G.edges →
            ∃ P : Ssc.D1.CallPlacement G, Ssc.D1.choosePlacement I.s d G=some P ∧ P.Quantitative I.s d ∧ G.edges*(2*2^P.a-1)<2^f.natDegree) := by
  obtain ⟨s₀,schedule⟩ := ssc_d1_recursive_schedule C hC
  refine ⟨s₀,?_⟩
  intro I entry hs admiss
  have one : 1<2*(C*I.s)*(I.s+1)+1 := by
    have size := admiss.1
    have : 0<C*I.s := Nat.mul_pos hC (by omega)
    nlinarith
  let e := Ssc.D1.extensionDegree C I.s
  have ep : 0<e := Nat.clog_pos (by decide : 1<2) one
  obtain ⟨f,mon,degree,binary,irr⟩ := ssc_d1_extension_polynomial e ep
  have fd : 0<f.natDegree := degree ▸ ep
  have card : 2^e<2*(2*(C*I.s)*(I.s+1)+1) := by
    have low := Nat.pow_pred_clog_lt_self (by decide : 1<2) one
    change 2^(e-1)<_ at low
    calc
      (2:ℕ)^e = 2*2^(e-1) := by conv_lhs => rw [show e=e-1+1 by omega,pow_succ']; 
      _ < _ := Nat.mul_lt_mul_of_pos_left low (by decide)
  refine ⟨f,mon,degree,irr,binary,degree ▸ card,ssc_d1_recursive_output I entry mon fd irr admiss.2.2.2.1 admiss.2.1,?_⟩
  intro d G p call
  obtain ⟨valid,edges,pos,verts⟩ := ssc_d1_tree_invariants C b I admiss entry mon fd call
  obtain ⟨leaf,internal⟩ := schedule I.s d G hs valid edges
  refine ⟨valid,edges,pos,verts,leaf,?_⟩
  intro active
  obtain ⟨P,ran,qual,enough⟩ := internal active
  exact ⟨P,ran,qual,degree ▸ enough⟩
