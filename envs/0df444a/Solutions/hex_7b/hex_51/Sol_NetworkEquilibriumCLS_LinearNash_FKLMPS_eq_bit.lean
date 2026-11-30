-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.eq_bit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:59:29.007661+00:00
-- url     : https://prove2.me/submissions/94615172-bccd-43f2-ab84-422c579650c2

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

open Finset NetworkEquilibriumCLS.LinearNash

theorem ND_node_bias_aux (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (L : List (Fin G.n)) (hL : L.Nodup)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ L then G.wt q * G.wt r else 0) (hq : 0 < G.wt q)
    (c : Bool)
    (hdom : ((L.filter (fun r => b r = c)).map G.wt).sum <
      ((L.filter (fun r => b r = !c)).map G.wt).sum) : b q = c := by
  apply NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated G.edgeW b hb q L.toFinset c
  have hc : ∑ r ∈ L.toFinsetᶜ, symW G.edgeW q r = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [hN r, if_neg (by simpa using hr)]
  have key : ∀ d : Bool, ∑ r ∈ L.toFinset.filter (fun r => b r = d), symW G.edgeW q r =
      G.wt q * ((L.filter (fun r => b r = d)).map G.wt).sum := by
    intro d
    have e : L.toFinset.filter (fun r => b r = d) = (L.filter (fun r => b r = d)).toFinset := by
      ext r; simp
    rw [e, List.sum_toFinset _ (hL.filter _), ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [hN r, if_pos (List.mem_of_mem_filter hr)]
  rw [hc, add_zero, key, key]
  exact Nat.mul_lt_mul_of_pos_left hdom hq

theorem solution (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (I T e1 e2 e3 e4 e5 R z4 z5 zR C : Fin G.n)
    (d1 : [I, e2, e4].Nodup) (d2 : [e1, e5].Nodup) (d3 : [T, e5].Nodup)
    (d4 : [e1, T, z4, R].Nodup) (d5 : [e2, e3, z5, R].Nodup) (dR : [e4, e5, zR, C].Nodup)
    (hz4 : b z4 = false) (hz5 : b z5 = false) (hzR : b zR = false)
    (p1 : 0 < G.wt e1) (p2 : 0 < G.wt e2) (p3 : 0 < G.wt e3) (p4 : 0 < G.wt e4)
    (p5 : 0 < G.wt e5) (pR : 0 < G.wt R)
    (N1 : ∀ r, symW G.edgeW e1 r = if r ∈ [I, e2, e4] then G.wt e1 * G.wt r else 0)
    (N2 : ∀ r, symW G.edgeW e2 r = if r ∈ [e1, e5] then G.wt e2 * G.wt r else 0)
    (N3 : ∀ r, symW G.edgeW e3 r = if r ∈ [T, e5] then G.wt e3 * G.wt r else 0)
    (N4 : ∀ r, symW G.edgeW e4 r = if r ∈ [e1, T, z4, R] then G.wt e4 * G.wt r else 0)
    (N5 : ∀ r, symW G.edgeW e5 r = if r ∈ [e2, e3, z5, R] then G.wt e5 * G.wt r else 0)
    (NR : ∀ r, symW G.edgeW R r = if r ∈ [e4, e5, zR, C] then G.wt R * G.wt r else 0)
    (w1 : G.wt e2 + G.wt e4 < G.wt I) (w2 : G.wt e5 < G.wt e1) (w3 : G.wt e5 < G.wt T)
    (w4 : G.wt e1 = G.wt T) (w4' : G.wt R < G.wt z4) (w4'' : G.wt z4 + G.wt R < G.wt e1 + G.wt T)
    (w5 : G.wt e2 = G.wt e3) (w5' : G.wt R < G.wt z5)
    (w5'' : G.wt z5 + G.wt R < G.wt e2 + G.wt e3)
    (wR : G.wt e4 = G.wt e5) (wR' : G.wt C < G.wt zR)
    (wR'' : G.wt zR + G.wt C < G.wt e4 + G.wt e5) :
    b R = xor (b I) (b T) := by
  -- e1 = ¬I
  have h1 : b e1 = !b I := by
    apply ND_node_bias_aux G b hb e1 _ d1 N1 p1
    cases hI : b I <;> cases h2 : b e2 <;> cases h4 : b e4 <;> simp [hI, h2, h4] <;> omega
  have h2 : b e2 = !b e1 := by
    apply ND_node_bias_aux G b hb e2 _ d2 N2 p2
    cases h1' : b e1 <;> cases h5 : b e5 <;> simp [h1', h5] <;> omega
  have h3 : b e3 = !b T := by
    apply ND_node_bias_aux G b hb e3 _ d3 N3 p3
    cases hT : b T <;> cases h5 : b e5 <;> simp [hT, h5] <;> omega
  have hz4' := hz4; have hz5' := hz5; have hzR' := hzR
  cases hI : b I <;> cases hT : b T <;> simp only [hI, hT, Bool.not_false, Bool.not_true] at h1 h2 h3 ⊢
  · -- I = T = false : e4 = e5 = true, R = false
    have h4 : b e4 = true := by
      apply ND_node_bias_aux G b hb e4 _ d4 N4 p4
      cases hR : b R <;> simp [h1, hT, hz4, hR] <;> omega
    have h5 : b e5 = true := by
      apply ND_node_bias_aux G b hb e5 _ d5 N5 p5
      cases hR : b R <;> simp [h2, h1, h3, hz5, hR] <;> omega
    apply ND_node_bias_aux G b hb R _ dR NR pR
    cases hC : b C <;> simp [h4, h5, hzR, hC] <;> omega
  · -- I = false, T = true : e4 = false, e5 = true, R = true
    have h4 : b e4 = false := by
      apply ND_node_bias_aux G b hb e4 _ d4 N4 p4
      cases hR : b R <;> simp [h1, hT, hz4, hR] <;> omega
    have h5 : b e5 = true := by
      apply ND_node_bias_aux G b hb e5 _ d5 N5 p5
      cases hR : b R <;> simp [h2, h1, h3, hz5, hR] <;> omega
    apply ND_node_bias_aux G b hb R _ dR NR pR
    cases hC : b C <;> simp [h4, h5, hzR, hC] <;> omega
  · have h4 : b e4 = true := by
      apply ND_node_bias_aux G b hb e4 _ d4 N4 p4
      cases hR : b R <;> simp [h1, hT, hz4, hR] <;> omega
    have h5 : b e5 = false := by
      apply ND_node_bias_aux G b hb e5 _ d5 N5 p5
      cases hR : b R <;> simp [h2, h1, h3, hz5, hR] <;> omega
    apply ND_node_bias_aux G b hb R _ dR NR pR
    cases hC : b C <;> simp [h4, h5, hzR, hC] <;> omega
  · have h4 : b e4 = true := by
      apply ND_node_bias_aux G b hb e4 _ d4 N4 p4
      cases hR : b R <;> simp [h1, hT, hz4, hR] <;> omega
    have h5 : b e5 = true := by
      apply ND_node_bias_aux G b hb e5 _ d5 N5 p5
      cases hR : b R <;> simp [h2, h1, h3, hz5, hR] <;> omega
    apply ND_node_bias_aux G b hb R _ dR NR pR
    cases hC : b C <;> simp [h4, h5, hzR, hC] <;> omega
