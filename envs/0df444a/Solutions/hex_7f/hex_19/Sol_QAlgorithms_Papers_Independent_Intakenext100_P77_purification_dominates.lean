-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P77.purification_dominates
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:40:05.133906+00:00
-- url     : https://prove2.me/submissions/7dd41bb0-9502-48c5-acd9-3b01d8411d6b

import Definitions.hex_fa.hex_d2.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P77
open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)
open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace H24

open Matrix Kronecker

theorem add_self_q {n : ℕ} (a : Qubits n) : a + a = 0 := by
  funext x; show a x + a x = false; cases a x <;> rfl

theorem trace_purif {n : ℕ} {Q : Type} (E : Probes n Q) (i : Qubits n) :
    traceRight (pureDensity (errorPurification E i)) = probeDensity E i := by
  funext q r
  simp only [traceRight, pureDensity, errorPurification, probeDensity, Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.addLeft i) (fun h => E i (i + h) q * conj (E i (i + h) r))
    (fun j => E i j q * conj (E i j r)) fun h => rfl

theorem pushLaw_pair {X Y : Type} [Fintype X] [Fintype Y] (w : X × Y → ℝ) :
    pushLaw w (fun z => (id z.1, z.2)) = w := by
  funext z
  simp [pushLaw]

theorem pushLaw_snd {X Y : Type} [Fintype X] [Fintype Y] (w : X × Y → ℝ) (y : Y) :
    pushLaw w Prod.snd y = ∑ x, w (x, y) := by
  simp [pushLaw, Fintype.sum_prod_type]

theorem H_le {X Y : Type} [Fintype X] [Fintype Y] (w : X × Y → ℝ) (hw : ∀ z, 0 ≤ w z) :
    shannon (pushLaw w Prod.snd) ≤ shannon (pushLaw w (fun z => (id z.1, z.2))) := by
  rw [pushLaw_pair]
  unfold shannon
  rw [neg_le_neg_iff, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [pushLaw_snd, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hw (x, y)).eq_or_lt with h | h
  · rw [← h]; simp
  · refine mul_le_mul_of_nonneg_left ?_ h.le
    refine Real.logb_le_logb_of_le (by norm_num) h ?_
    exact Finset.single_le_sum (f := fun x => w (x, y)) (fun x _ => hw (x, y)) (Finset.mem_univ x)

theorem MI_le {X Y : Type} [Fintype X] [Fintype Y] (w : X × Y → ℝ) (hw : ∀ z, 0 ≤ w z) :
    classicalMutualInfo w (fun z => id z.1) Prod.snd ≤ shannon (pushLaw w (fun z => id z.1)) := by
  have := H_le w hw
  unfold classicalMutualInfo
  linarith

theorem effectProb_pure_nonneg {I : Type} [Fintype I] (M : Matrix I I ℂ) (hM : M.PosSemidef)
    (φ : EuclideanSpace ℂ I) : 0 ≤ effectProb M (pureDensity φ) := by
  have h := hM.re_dotProduct_nonneg (fun a => φ a)
  have e : (M * pureDensity φ).trace = star (fun a => φ a) ⬝ᵥ (M *ᵥ (fun a => φ a)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [RCLike.star_def]; ring
  unfold effectProb
  rw [e]; exact h

theorem pushLaw_fst {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (p : X → ℝ)
    (ρ : X → Matrix I I ℂ) (M : Measurement I) :
    pushLaw (measuredWeights p ρ M) (fun z => id z.1) = fun x => p x * (ρ x).trace.re := by
  funext x
  have hs : ∑ o, effectProb (M.effect o) (ρ x) = (ρ x).trace.re := by
    unfold effectProb
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, M.valid.2, one_mul]
  simp only [pushLaw, measuredWeights, Fintype.sum_prod_type, id]
  rw [Finset.sum_eq_single x]
  · simp [← Finset.mul_sum, hs]
  · intro b _ hb; simp [hb]
  · simp

def lift {Q B : Type} [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    (M : Measurement Q) : Measurement (Q × B) :=
  ⟨M.outcomes, M.positive, fun k => M.effect k ⊗ₖ (1 : Matrix B B ℂ),
    ⟨fun k => (M.valid.1 k).kronecker Matrix.PosSemidef.one, by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
      rw [← Matrix.sum_apply, M.valid.2]
      exact congrFun (congrFun (Matrix.one_kronecker_one (α := ℂ) (m := Q) (n := B)) (a, b)) (a', b')⟩⟩

theorem lift_prob {Q B : Type} [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    (A : Matrix Q Q ℂ) (σ : Matrix (Q × B) (Q × B) ℂ) :
    effectProb (A ⊗ₖ (1 : Matrix B B ℂ)) σ = effectProb A (traceRight σ) := by
  unfold effectProb
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, traceRight, Matrix.of_apply, Matrix.one_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single b']
  · simp
  · intro b _ hb; simp [hb]
  · simp

end H24

open scoped Kronecker

theorem solution {n d : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n)
    (hpos : 0 < testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT (fun _ => false)) :
    let E := conditionedSymmetric U e0 iT jT
    (∀ i, traceRight (pureDensity (errorPurification E i)) = probeDensity E i) ∧
    ∀ p : Law (Qubits n),
      ensembleAccessibleInfo p.prob (probeDensity E) id ≤
        ensembleAccessibleInfo p.prob (fun i => pureDensity (errorPurification E i)) id := by
  intro E
  refine ⟨fun i => H24.trace_purif E i, fun p => ?_⟩
  unfold ensembleAccessibleInfo
  refine csSup_le_csSup ?_ ?_ ?_
  · refine ⟨shannon (fun x => p.prob x *
      (pureDensity (errorPurification E x)).trace.re), ?_⟩
    rintro v ⟨M, rfl⟩
    rw [← H24.pushLaw_fst p.prob _ M]
    refine H24.MI_le _ fun z => ?_
    exact mul_nonneg (p.nonneg _) (H24.effectProb_pure_nonneg _ (M.valid.1 _) _)
  · exact ⟨_, ⟨⟨1, by decide, fun _ => 1, ⟨fun _ => Matrix.PosSemidef.one, by simp⟩⟩, rfl⟩⟩
  · rintro v ⟨M, rfl⟩
    refine ⟨H24.lift M, ?_⟩
    have : measuredWeights p.prob (probeDensity E) M =
        measuredWeights p.prob (fun i => pureDensity (errorPurification E i))
          (H24.lift (B := Qubits n) M) := by
      funext z
      show p.prob z.1 * effectProb (M.effect z.2) (probeDensity E z.1) =
        p.prob z.1 * effectProb (M.effect z.2 ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ))
          (pureDensity (errorPurification E z.1))
      rw [H24.lift_prob, H24.trace_purif]
    rw [this]
    rfl
