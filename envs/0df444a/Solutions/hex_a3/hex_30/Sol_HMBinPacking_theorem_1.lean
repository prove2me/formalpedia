-- Prove2me | solution 1 for HMBinPacking.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:22:24.2318+00:00
-- url     : https://prove2.me/submissions/10d5dac3-f45d-4034-956d-3a2185836fba

import Mathlib
import Theorems.hex_5f.hex_66.Thm_HMBinPacking_lemma_5
import Theorems.hex_86.hex_18.Thm_HMBinPacking_lemma_8
import Theorems.hex_ca.hex_f9.Thm_HMBinPacking_flat_integer_feasibility_geometry
import Theorems.hex_9b.hex_3d.Thm_HMBinPacking_oracle_composition_parameter_bound
import Theorems.hex_4b.hex_cf.Thm_HMBinPacking_clocked_oracle_simulation_on_encoded_instances

open HMBinPacking
open ExponomialAssortment.FPTAS (encodeNat encodeRat)

private theorem extendOutput {M : Turing.TM2ComputableAux Bool Bool} {q w : List Bool} {a b : ℕ}
    (h : OutputsWithin M q w a) (hab : a ≤ b) : OutputsWithin M q w b := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hab⟩⟩

private theorem extendOracle {A : OracleMachine} {O : List Bool → List Bool} {q w : List Bool}
    {a b : ℕ} (h : ORunsWithin A O q w a a) (hab : a ≤ b) : ORunsWithin A O q w b b := by
  obtain ⟨j,hj,hr,hq⟩ := h
  exact ⟨j,hj.trans hab,hr,fun i hi x hx hl => (hq i hi x hx hl).trans hab⟩

private theorem monoTime {a b : ℕ} (hab : a ≤ b) (n m : ℕ) (hm : 1 ≤ m) :
    2^(a*n^3)*m^a ≤ 2^(b*n^3)*m^b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab))
    (Nat.pow_le_pow_right hm hab)

set_option maxHeartbeats 800000 in
theorem solution :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ), ∀ I : Instance,
      (Feasible I →
        OutputsWithin M (encodeInstance I) [true] (2 ^ (I.d ^ (c * I.d)) * inputLength I ^ c)) ∧
      (¬ Feasible I →
        OutputsWithin M (encodeInstance I) [false] (2 ^ (I.d ^ (c * I.d)) * inputLength I ^ c)) := by
  obtain ⟨S,e,hS⟩ := lemma_8
  obtain ⟨a,A,hA⟩ := lemma_5 e
  let k := max e a
  have hek : e ≤ k := le_max_left _ _
  have hak : a ≤ k := le_max_right _ _
  obtain ⟨M,p,hM⟩ := clocked_oracle_simulation_on_encoded_instances A S k
  obtain ⟨c,hC⟩ := oracle_composition_parameter_bound k p
  refine ⟨M,c,fun I => ?_⟩
  let L := inputLength I
  let σ := D I + 2*L + 7
  let t := 2 ^ (k * (D I)^3) * σ^k
  obtain ⟨hd,hR,henc,hclosed,hconv,hbox,hfeas⟩ := flat_integer_feasibility_geometry I
  have hL : 1 ≤ L := by
    simp only [L, inputLength, encodeInstance, encodeNat, List.length_append,
      List.length_cons,List.length_nil,List.length_replicate]
    omega
  obtain ⟨O,hagree,hsim⟩ := hM I
  have horacle (y : Fin (D I) → ℚ) : IsSepAnswer (KFlat I) y (O (encVec y)) ∧
      (O (encVec y)).length ≤ (σ + (encVec y).length)^e := by
    obtain ⟨w,hw,hsep,hlen⟩ := hS I y
    have hc : 2^(e*I.d^3)*(inputLength I+(encVec y).length)^e ≤
        2^(k*I.d^3)*(inputLength I+(encVec y).length)^k := by
      have : 1 ≤ inputLength I + (encVec y).length := by change 1 ≤ L + _; omega
      exact monoTime hek _ _ this
    rw [hagree _ _ (extendOutput hw hc)]
    exact ⟨hsep, hlen.trans (Nat.pow_le_pow_left (by dsimp [σ,L]; omega) _)⟩
  have hσ : D I + enc (2^L : ℚ) ≤ σ := by rw [henc]; dsimp [σ,L]; omega
  obtain ⟨w,hr,hw⟩ := hA (D I) hd (2^L : ℚ) hR σ hσ (KFlat I)
    hclosed hconv hbox O horacle
  have htime : 2^(a*(D I)^3)*σ^a ≤ t := by
    have : 1 ≤ σ := by dsimp only [σ]; omega
    exact monoTime hak _ _ this
  have hrun := extendOutput (hsim w t (extendOracle hr htime)) (hC I)
  rcases hw with ⟨z,rfl,hz⟩ | ⟨rfl,hn⟩
  · exact ⟨fun _ => hrun,fun h => (h (hfeas.mpr ⟨z,hz⟩)).elim⟩
  · refine ⟨fun h => ?_,fun _ => hrun⟩
    obtain ⟨z,hz⟩ := hfeas.mp h
    exact (hn z hz).elim
