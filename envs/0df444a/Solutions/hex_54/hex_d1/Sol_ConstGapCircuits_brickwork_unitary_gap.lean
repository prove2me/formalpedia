-- Prove2me | solution 1 for ConstGapCircuits.brickwork_unitary_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:48:34.61969+00:00
-- url     : https://prove2.me/submissions/8ea08388-14f7-42c6-9591-d5ced17420b8

import Theorems.hex_97.hex_19.Thm_ConstGapCircuits_CG_unitary_chain_part
import Theorems.hex_9f.hex_4c.Thm_ConstGapCircuits_CG_brick_from_chain
import Theorems.hex_84.hex_67.Thm_ConstGapCircuits_CG_localUnitary_commute

open scoped ComplexOrder
open ConstGapCircuits

namespace BRUCAux

theorem suSC (n : ℕ) : SecondCountableTopology (SU n) := by
  have : SecondCountableTopology (Matrix (Qubits n) (Qubits n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

instance suMM (n : ℕ) : MeasurableMul₂ (SU n) := by
  have := suSC n
  exact ContinuousMul.measurableMul₂

instance repNonempty {G : Type} [Group G] [TopologicalSpace G] : Nonempty (UnitaryRep G) :=
  ⟨⟨0, 1, continuous_const⟩⟩

theorem edge_disjoint (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    Disjoint (edgeSupport n i) (edgeSupport n j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [edgeSupport, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h2 | h2 <;> simp [Fin.ext_iff] at h2 <;> omega

end BRUCAux

open BRUCAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    (1 / (2 : ℝ)^53) < spectralGap (bruc n) := by
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  set c : ℝ := 1 / (9 * (2 : ℝ)^45 * ((n - 1 : ℕ) : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hmin : min 1 (((n - 1 : ℕ) : ℝ) / 4 * c) = 1 / (36 * (2 : ℝ)^45) := by
    have : ((n - 1 : ℕ) : ℝ) / 4 * c = 1 / (36 * (2 : ℝ)^45) := by
      rw [hc]; field_simp; ring
    rw [this]; apply min_eq_right; rw [div_le_one (by positivity)]; norm_num
  have hlt : 1 / (2 : ℝ)^53 < 1 - (1 - (1 / 4) * min 1 (((n - 1 : ℕ) : ℝ) / 4 * c)) := by
    rw [hmin]; norm_num
  refine lt_of_lt_of_le hlt ?_
  apply le_ciInf
  intro ρ
  unfold repGap essentialNorm
  have hb := CG.brick_from_chain n hn (fun j => localUnitary (edgeSupport n j))
    (fun i j hij => CG.localUnitary_commute _ _ (edge_disjoint n i j hij)) ρ c hc0
    (CG.unitary_chain_part n hn ρ)
  have : moment (bruc n) ρ = moment (brickwork n (fun j => haarOn (localUnitary (edgeSupport n j)))) ρ := rfl
  rw [this]
  linarith
