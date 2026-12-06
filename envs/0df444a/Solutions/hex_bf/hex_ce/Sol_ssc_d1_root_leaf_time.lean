-- Prove2me | solution 1 for ssc_d1_root_leaf_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:20:25.536149+00:00
-- url     : https://prove2.me/submissions/2d5e74fd-d55f-4a63-9fff-c290718e72be

import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Theorems.hex_26.hex_a0.Thm_ssc_d1_direct_machine
import Theorems.hex_56.hex_3f.Thm_ssc_d1_leaf_exponent

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf

/-- The direct TM meets the full D.1 rate on a root below the leaf threshold and on all
inputs below any fixed scale, including the finite exceptions to the recursive schedule. -/
theorem solution (C A b vdeg cutoff : ℕ) (density : 0<C) {q} (M : Machine q) :
    ∃ (states : ℕ) (solver : Machine states) (c D : ℕ),0<c ∧
      ∀ (I : Input) (entry : Entry I),Admissible C vdeg I → Evaluates M A b I entry →
        I.s≤cutoff ∨ I.edges≤leafThreshold I.s (Nat.clog 2 I.s) →
        let N := I.s+(encode I).length+2
        ∃ t,HaltsUsing solver (encode I) (fun bits=>bits=record I (value I entry)) t (N^D) ∧
          (t:ℝ)≤(N:ℝ)^D*(2:ℝ)^((c:ℝ)*cspExponent I.s) := by
  obtain ⟨states,T,d,run⟩ := ssc_d1_direct_machine C A b vdeg density M
  refine ⟨states,T,rate C A,d+C*cutoff,by unfold rate; omega,?_⟩
  intro I entry admiss eval use
  let N := I.s+(encode I).length+2
  let E := if I.s≤cutoff then 0 else I.edges
  have room : E≤leafThreshold I.s (Nat.clog 2 I.s) := by
    by_cases h : I.s≤cutoff
    · simp [E,h]
    · simpa [E,h] using use.resolve_left h
  have small : I.edges≤E+C*cutoff := by
    by_cases h : I.s≤cutoff
    · simpa [E,h] using admiss.2.2.2.2.2.1.trans (Nat.mul_le_mul_left C h)
    · simp [E,h]
  have orig : originalWidth A I.s≤vertexWidth C A I.s := Nat.mul_le_mul_right _ (by omega : A≤A+65*C+13)
  have cmp : originalWidth A I.s+I.edges≤C*cutoff+(vertexWidth C A I.s+E) := by omega
  have large : 2≤N := by dsimp [N]; omega
  have space : N^d≤N^(d+C*cutoff) := Nat.pow_le_pow_right (by omega) (by omega)
  have absorbed : 2^(C*cutoff)≤N^(C*cutoff) := Nat.pow_le_pow_left large _
  obtain ⟨t,steps,halt⟩ := run I entry admiss eval
  have h : t≤N^(d+C*cutoff)*2^(vertexWidth C A I.s+E) := calc
    _ ≤ N^d*2^(originalWidth A I.s+I.edges) := steps
    _ ≤ N^d*2^(C*cutoff+(vertexWidth C A I.s+E)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cmp)
    _ = (N^d*2^(C*cutoff))*2^(vertexWidth C A I.s+E) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := by rw [pow_add N d (C*cutoff)]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ absorbed)
  have fp : (t:ℝ)≤(N:ℝ)^(d+C*cutoff)*(2:ℝ)^(vertexWidth C A I.s+E) := by exact_mod_cast h
  have limit := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (ssc_d1_leaf_exponent C A I.s E admiss.1 room)
  rw [Real.rpow_natCast] at limit
  obtain ⟨cfg,pos,lo,hi,bits,tr,stop,output,ans,l,r,used,visited⟩ := halt
  exact ⟨t,⟨cfg,pos,lo,hi,bits,tr,stop,output,ans,l,r,used.trans space,visited⟩,fp.trans (mul_le_mul_of_nonneg_left limit (by positivity))⟩
