-- Prove2me | solution 1 for ConstGapCircuits.CG.brcc_rep_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:41.56658+00:00
-- url     : https://prove2.me/submissions/1d5ea1ed-444c-4c06-be56-85fe9af166c0

import Theorems.hex_a0.hex_a9.Thm_ConstGapCircuits_CG_clifford_chain_part
import Theorems.hex_9f.hex_4c.Thm_ConstGapCircuits_CG_brick_from_chain
import Theorems.hex_84.hex_67.Thm_ConstGapCircuits_CG_localUnitary_commute

open scoped ComplexOrder
open ConstGapCircuits

namespace BRCCAux

theorem suSC (n : ℕ) : SecondCountableTopology (SU n) := by
  have : SecondCountableTopology (Matrix (Qubits n) (Qubits n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

instance clMM (n : ℕ) : MeasurableMul₂ (Cl n) := by
  have := suSC n
  have : SecondCountableTopology (Cl n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact ContinuousMul.measurableMul₂

theorem edge_disjoint (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    Disjoint (edgeSupport n i) (edgeSupport n j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [edgeSupport, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h2 | h2 <;> simp [Fin.ext_iff] at h2 <;> omega

theorem localClifford_commute {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ∀ a ∈ localClifford S, ∀ b ∈ localClifford T, a * b = b * a := by
  intro a ha b hb
  apply Subtype.ext
  exact CG.localUnitary_commute S T hST _ ha _ hb

end BRCCAux

open BRCCAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (moment (brcc n) ρ - invariantProjector ρ) ≤ 79 / 80 := by
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  set c : ℝ := 1 / (5 * ((n - 1 : ℕ) : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hmin : min 1 (((n - 1 : ℕ) : ℝ) / 4 * c) = 1 / 20 := by
    have : ((n - 1 : ℕ) : ℝ) / 4 * c = 1 / 20 := by
      rw [hc]; field_simp; ring
    rw [this]; norm_num
  have hb := CG.brick_from_chain n hn (fun j => localClifford (edgeSupport n j))
    (fun i j hij => localClifford_commute _ _ (edge_disjoint n i j hij)) ρ c hc0
    (CG.clifford_chain_part n hn ρ)
  rw [hmin] at hb
  have : moment (brcc n) ρ = moment (brickwork n (fun j => haarOn (localClifford (edgeSupport n j)))) ρ := rfl
  rw [this]
  linarith
