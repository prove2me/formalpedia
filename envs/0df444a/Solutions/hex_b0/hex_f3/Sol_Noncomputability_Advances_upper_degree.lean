-- Prove2me | solution 1 for Noncomputability.Advances.upper_degree
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:21:47.918037+00:00
-- url     : https://prove2.me/submissions/0f3a51e3-24ce-4dfd-9caf-47c1bf8b2d89

import Definitions.hex_92.hex_5d.Def_NCCode04
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_8f.hex_e2.Def_NCReduction

/- Positivity.Approximation -/
section
/-!
# Computable enclosures for coherent information

The two estimates use the same rational input table. The lower estimate
subtracts the error on the reference and receiver system and the upper
one adds the error on the receiver. No environment data enters the search.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open RationalMatrix (Table matrix)
open Filter Topology

def estimate (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  (RationalMatrix.entropySum (s.2.1, Evaluate.receiver s t) k).val -
    (RationalMatrix.entropySum (s.2.1 * s.1, Evaluate.joint s t) k).val

def lower (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  estimate s t k - (↑(s.2.1 * s.1) : ℝ) / ((k : ℝ) + 1)

def upper (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  estimate s t k + (s.2.1 : ℝ) / ((k : ℝ) + 1)

section Programs
variable {α : Type} [Primcodable α] {s : α → MatrixCode} {t : α → Table} {k : α → ℕ}

theorem estimate_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => estimate (s x) (t x) (k x) := by
  have ho := Computable.fst.comp (Computable.snd.comp hs)
  have hi := Computable.fst.comp hs
  have hprod := Primrec.nat_mul.to_comp.comp ho hi
  have a := RationalMatrix.entropySum_rec.to_comp.comp
    (ho.pair (Evaluate.receiver_rec.to_comp.comp hs ht)) hk
  have b := RationalMatrix.entropySum_rec.to_comp.comp
    (hprod.pair (Evaluate.joint_rec.to_comp.comp hs ht)) hk
  exact Named.sub ⟨_, a, fun _ => rfl⟩ ⟨_, b, fun _ => rfl⟩

theorem lower_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => lower (s x) (t x) (k x) := by
  have ho := Computable.fst.comp (Computable.snd.comp hs)
  have hi := Computable.fst.comp hs
  have h := Named.nat (Primrec.nat_mul.to_comp.comp ho hi)
  simpa only [lower, Nat.cast_succ] using
    (estimate_named hs ht hk).sub (h.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

theorem upper_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => upper (s x) (t x) (k x) := by
  have h := Named.nat (Computable.fst.comp (Computable.snd.comp hs))
  simpa only [upper, Nat.cast_succ] using
    (estimate_named hs ht hk).add (h.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

end Programs

variable {T : Channel} {s : MatrixCode} {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (he : Encodes s T) (hρ : ρ.matrix = matrix T.input t)

include he hρ in
theorem estimate_eq (k : ℕ) :
    estimate s t k = entropySum (T.kraus.output ρ).matrix k -
      entropySum (choiProduct T ρ.matrix) k := by
  have hj : matrix (T.output * T.input) (Evaluate.joint s t) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (choiProduct T ρ.matrix) := by
    ext a b : 1
    obtain ⟨⟨x,i⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective a
    obtain ⟨⟨y,j⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective b
    rw [Evaluate.matrix_joint he]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      choiProduct, Matrix.of_apply, hρ]
  have hm (d : ℕ) (u : Table) : (RationalMatrix.entropySum (d,u) k).val =
      entropySum (matrix d u) k := RationalMatrix.val_entropySum d u k
  rw [estimate, he.dims.1, he.dims.2, hm, hm, Evaluate.matrix_receiver he,
    ← hρ, hj, entropySum_reindex, KrausChannel.output_matrix]

include he hρ in
theorem coherent_enclosure (k : ℕ) :
    lower s t k ≤ coherent T.kraus ρ ∧ coherent T.kraus ρ ≤ upper s t k := by
  rw [lower, upper, estimate_eq he hρ, he.dims.1, he.dims.2, coherent]
  have hb := entropySum_bounds (T.kraus.output ρ) k
  rw [Fintype.card_fin] at hb
  have hc := complementary_bounds T ρ k
  dsimp only at hc
  constructor <;> linarith

include he hρ in
theorem coherent_limits :
    Tendsto (lower s t) atTop (𝓝 (coherent T.kraus ρ)) ∧
    Tendsto (upper s t) atTop (𝓝 (coherent T.kraus ρ)) := by
  have zero (d : ℕ) : Tendsto (fun k : ℕ => (d : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  have hw : Tendsto (fun k => upper s t k - lower s t k) atTop (𝓝 0) := by
    simpa only [upper, lower, add_sub_sub_cancel, add_zero] using
      (zero s.2.1).add (zero (s.2.1 * s.1))
  have h := coherent_enclosure he hρ
  constructor
  · have a := (tendsto_const_nhds (x := coherent T.kraus ρ)).sub hw
    rw [sub_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds
      (fun k => by have := (h k).2; dsimp; linarith) (fun k => (h k).1)
  · have a := (tendsto_const_nhds (x := coherent T.kraus ρ)).add hw
    rw [add_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
      (fun k => (h k).2) (fun k => by have := (h k).1; dsimp; linarith)

end CapacityPositivity
end
end


/- Positivity.QuantumSearch -/
section
/-!
# Recognition of strict lower bounds on quantum capacity

A witness consists of a block index, a matrix of Gaussian rational numbers,
and an order of truncation. The test checks that the matrix has positive
Gram trace before treating its normalized Gram matrix as a state.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel Nonadditivity Entropy Channels
open RationalMatrix (Table matrix)
open Filter Topology

theorem strict_limit_test {x y : ℝ} {u : ℕ → ℝ} (hx : 0 ≤ x)
    (hu : ∀ k, u k ≤ y) (ht : Tendsto u atTop (𝓝 y)) :
    x * Real.log 2 < y ↔ ∃ k, x * logUpper k < u k := by
  constructor
  · intro h
    have hd := ht.sub ((tendsto_const_nhds (x := x)).mul logUpper_tendsto)
    obtain ⟨k,hk⟩ := (hd.eventually_const_lt (sub_pos.mpr h)).exists
    exact ⟨k, sub_pos.mp hk⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_le_logUpper k) hx) (hk.trans_le (hu k))

theorem price_named {α : Type} [Primcodable α] (r : ℚ) {n k : α → ℕ}
    (hn : Computable n) (hk : Computable k) :
    Named fun a => (r : ℝ) * (↑(n a + 1 : ℕ) : ℝ) * logUpper (k a) := by
  obtain ⟨z,hz⟩ := Fraction.rat_surjective r
  have hr : Named (fun _ : α => (r : ℝ)) :=
    ⟨_, Computable.const z, fun _ => by rw [Fraction.val, hz]⟩
  exact (hr.mul (Named.nat (Computable.succ.comp hn))).mul (logUpper_named.comp hk)

def quantumTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : Table × ℕ) : Prop :=
  0 < (Evaluate.mass (s.1,w.1)).val ∧
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 <
      lower s (Evaluate.normalize (s.1,w.1)) w.2

theorem quantumTest_computable (r : ℚ) :
    ComputablePred (fun z : MatrixCode × ℕ × Table × ℕ =>
      quantumTest r z.1 z.2.1 z.2.2) := by
  let X := MatrixCode × ℕ × Table × ℕ
  have hs : Computable (fun z : X => z.1) := Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hA := (Computable.fst.comp hs).pair (Computable.fst.comp hw)
  have hk := Computable.snd.comp hw
  have hm : Named (fun z : X => (Evaluate.mass (z.1.1,z.2.2.1)).val) :=
    ⟨_, Evaluate.mass_rec.to_comp.comp hA, fun _ => rfl⟩
  have h0 : Named (fun _ : X => (0:ℝ)) := by simpa using Named.const (α := X) 0
  exact search_and (h0.lt hm) ((price_named r hn hk).lt
    (lower_named hs (Evaluate.normalize_rec.to_comp.comp hA) hk))

theorem quantumTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.q 0 ↔ ∃ w, quantumTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [lt_q_iff, zero_add, Nat.cast_one, mul_one]
  change (∃ ρ, x * Real.log 2 < coherent T.kraus ρ) ↔ _
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨A,σ,hA,ht⟩ := exists_rational_gram_states ρ
    obtain ⟨j,hj⟩ := ((coherent_tendsto T.kraus ht).eventually_const_lt hρ).exists
    obtain ⟨t,ht'⟩ := (RationalMatrix.table_iff _).mpr (hA j).1
    have hm : (σ j).matrix = matrix T.input (Evaluate.normalize (T.input,t)) := by
      rw [Evaluate.matrix_normalize, ht']
      exact (hA j).2.2.1
    obtain ⟨k,hk⟩ := (strict_limit_test hx (fun i => (coherent_enclosure he hm i).1)
      (coherent_limits he hm).1).mp hj
    refine ⟨(t,k), ?_⟩
    simp only [quantumTest, he.dims.1, Evaluate.val_mass, ht']
    exact ⟨(hA j).2.1, hk⟩
  · rintro ⟨⟨t,k⟩, hw⟩
    simp only [quantumTest, he.dims.1, Evaluate.val_mass] at hw
    let ρ := gramState (matrix T.input t) hw.1
    have hm : ρ.matrix = matrix T.input (Evaluate.normalize (T.input,t)) :=
      (Evaluate.matrix_normalize T.input t).symm
    exact ⟨ρ, (strict_limit_test hx (fun i => (coherent_enclosure he hm i).1)
      (coherent_limits he hm).1).mpr ⟨k, hw.2⟩⟩

/-- Semidecision for the strict quantum threshold, on every valid input code. -/
theorem recognizable_quantum (r : ℚ) (hr : 0 ≤ r) :
    RecognizableOn unrestricted (fun T => (r : ℝ) < T.Q) :=
  block_search _ (fun n T => (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.q 0)
    (quantumTest r) (quantumTest_computable r) (fun T => quantum_blocks T r)
    (fun _ _ n h => quantumTest_iff h hr n)

end CapacityPositivity
end
end


/- Positivity.PrivateSearch -/
section
/-!
# Recognition of strict lower bounds on private capacity

The search uses one ensemble code and one truncation order. A lower bound
on coherent information at the mean input is reduced by a weighted sum of
upper bounds at the signals. The validity check certifies the nonnegative
weights needed to preserve the direction of the inequalities.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel Nonadditivity Entropy
open RationalMatrix (matrix)
open EnsembleCode
open Filter Topology

/-- Lower bound on the private difference for a valid ensemble. -/
def privateLower (s : MatrixCode) (c : EnsembleCode.Code) (k : ℕ) : ℝ :=
  lower s (average s.1 c) k -
    ∑ i : Fin c.length, (c.get i).1.val * upper s (Evaluate.normalize (s.1, (c.get i).2)) k

theorem privateLower_named {α : Type} [Primcodable α]
    {s : α → MatrixCode} {c : α → EnsembleCode.Code} {k : α → ℕ}
    (hs : Computable s) (hc : Computable c) (hk : Computable k) :
    Named fun a => privateLower (s a) (c a) (k a) := by
  have hd := Computable.fst.comp hs
  have hm := lower_named hs (average_rec.to_comp.comp hd hc) hk
  have hi : Computable (fun z : α × ℕ => item (c z.1) z.2) :=
    item_rec.to_comp.comp (hc.comp Computable.fst) Computable.snd
  have hp : Named (fun z : α × ℕ => (item (c z.1) z.2).1.val) :=
    ⟨_, Computable.fst.comp hi, fun _ => rfl⟩
  have ht := Evaluate.normalize_rec.to_comp.comp
    ((hd.comp Computable.fst).pair (Computable.snd.comp hi))
  have hu := upper_named (hs.comp Computable.fst) ht (hk.comp Computable.fst)
  have hsum := Named.finSum (Primrec.list_length.to_comp.comp hc) (hp.mul hu)
  simpa only [privateLower, item_get] using hm.sub hsum

/-- An exact finite test on the supplied Choi table and the coded ensemble. -/
def privateTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : EnsembleCode.Code × ℕ) : Prop :=
  Valid s.1 w.1 ∧ (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 < privateLower s w.1 w.2

theorem privateTest_computable (r : ℚ) :
    ComputablePred (fun z : MatrixCode × ℕ × EnsembleCode.Code × ℕ =>
      privateTest r z.1 z.2.1 z.2.2) := by
  let X := MatrixCode × ℕ × EnsembleCode.Code × ℕ
  have hs : Primrec (fun z : X => z.1) := Primrec.fst
  have hn : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
  have hc := Primrec.fst.comp hw
  have hk := (Primrec.snd.comp hw).to_comp
  have hv := (valid_rec.comp (Primrec.fst.comp hs) hc).computablePred
  exact search_and hv ((price_named r hn.to_comp hk).lt (privateLower_named hs.to_comp hc.to_comp hk))

private theorem private_limit_test {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {x : ℝ} (hx : 0 ≤ x) {c : EnsembleCode.Code} (hc : Valid T.input c)
    {σ : Fin c.length → DensityMatrix (Fin T.input)} {ρ : DensityMatrix (Fin T.input)}
    (hσ : ∀ i, (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2)))
    (hρ : ρ.matrix = matrix T.input (average T.input c)) :
    x * Real.log 2 < coherent T.kraus ρ - ∑ i, (c.get i).1.val * coherent T.kraus (σ i) ↔
      ∃ k, x * logUpper k < privateLower s c k := by
  apply strict_limit_test hx
  · intro k
    rw [privateLower, he.dims.1]
    refine sub_le_sub (coherent_enclosure he hρ k).1 (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (coherent_enclosure he (hσ i) k).2 (hc.1 _ (c.get_mem i)).1
  · unfold privateLower
    rw [he.dims.1]
    refine (coherent_limits he hρ).1.sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
    exact tendsto_const_nhds.mul (coherent_limits he (hσ i)).2

/-- The test succeeds at some truncation order exactly for a strict block witness. -/
theorem privateTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.p 0 ↔ ∃ w, privateTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [lt_p_iff, zero_add, Nat.cast_one, mul_one]
  change (∃ e, x * Real.log 2 < privateDifference T.kraus e) ↔ _
  rw [private_code_iff]
  constructor
  · rintro ⟨c, σ, ρ, hc, hσ, hρ, h⟩
    obtain ⟨k, hk⟩ := (private_limit_test he hx hc hσ hρ).mp h
    exact ⟨(c,k), by simpa only [he.dims.1] using hc, hk⟩
  · rintro ⟨⟨c,k⟩, hw⟩
    have hc : Valid T.input c := by simpa only [he.dims.1] using hw.1
    obtain ⟨σ, ρ, hσ, hρ⟩ := valid_states hc
    exact ⟨c, σ, ρ, hc, hσ, hρ, (private_limit_test he hx hc hσ hρ).mpr ⟨k, hw.2⟩⟩

/-- Semidecision of a strict private threshold on every valid channel description. -/
theorem recognizable_private (r : ℚ) (hr : 0 ≤ r) :
    RecognizableOn unrestricted (fun T => (r : ℝ) < T.P) :=
  block_search _ (fun n T => (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.p 0)
    (privateTest r) (privateTest_computable r) (fun T => private_blocks T r)
    (fun _ _ n h => privateTest_iff h hr n)

end CapacityPositivity
end
end


/- Advances.Threshold.Search -/
section
/-!
# Enumerating strict quantum and private thresholds

Uniform comparisons of the encoded threshold use the same block
witnesses as in the fixed-threshold tests.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity
open CapacityPositivity.RationalMatrix (Table)

namespace Threshold

theorem price {α : Type} [Primcodable α] {r : α → Fraction} {n k : α → ℕ}
    (hr : Computable r) (hn : Computable n) (hk : Computable k) :
    Named fun a => (r a).val * (↑(n a + 1 : ℕ) : ℝ) * logUpper (k a) := by
  have h : Named fun a => (r a).val := ⟨_, hr, fun _ => rfl⟩
  exact (h.mul (Named.nat (Computable.succ.comp hn))).mul (logUpper_named.comp hk)

theorem ensemble_test (f : MatrixCode → EnsembleCode.Code → ℕ → ℝ)
    (hf : ∀ {α : Type} [Primcodable α] {s : α → MatrixCode}
      {c : α → EnsembleCode.Code} {k : α → ℕ},
      Computable s → Computable c → Computable k → Named fun z => f (s z) (c z) (k z)) :
    ComputablePred (fun z : Instance (EnsembleCode.Code × ℕ) =>
      EnsembleCode.Valid z.1.1.1 z.2.2.1 ∧
      z.1.2.val * (↑(z.2.1+1 : ℕ) : ℝ) * logUpper z.2.2.2 < f z.1.1 z.2.2.1 z.2.2.2) := by
  let X := Instance (EnsembleCode.Code × ℕ)
  have hs : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Computable (fun z : X => z.1.2) := Computable.snd.comp Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
  have hc := Primrec.fst.comp hw
  have hk := (Primrec.snd.comp hw).to_comp
  have hv := (EnsembleCode.valid_rec.comp (Primrec.fst.comp hs) hc).computablePred
  exact search_and hv ((price hr hn hk).lt (hf hs.to_comp hc.to_comp hk))

private theorem quantum_test :
    ComputablePred (fun z : Instance (Table × ℕ) =>
      quantumTest z.1.2.rat z.1.1 z.2.1 z.2.2) := by
  let X := Instance (Table × ℕ)
  have hs : Computable (fun z : X => z.1.1) := Computable.fst.comp Computable.fst
  have hr : Computable (fun z : X => z.1.2) := Computable.snd.comp Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hA := (Computable.fst.comp hs).pair (Computable.fst.comp hw)
  have hk := Computable.snd.comp hw
  have hm : Named (fun z : X => (Evaluate.mass (z.1.1.1,z.2.2.1)).val) :=
    ⟨_, Evaluate.mass_rec.to_comp.comp hA, fun _ => rfl⟩
  have h0 : Named (fun _ : X => (0:ℝ)) := by simpa using Named.const (α := X) 0
  exact search_and (h0.lt hm) ((price hr hn hk).lt
    (lower_named hs (Evaluate.normalize_rec.to_comp.comp hA) hk))

end Threshold

theorem quantum_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.Q :=
  Threshold.capacity Channel.Q (fun T => T.q 0) quantumTest Threshold.quantum_test
    (fun T => (T.q_nonneg 0).trans (T.q_le_Q 0)) quantum_blocks
    (fun _ _ h _ hr => quantumTest_iff h hr)

theorem private_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.P :=
  Threshold.capacity Channel.P (fun T => T.p 0) privateTest
    (Threshold.ensemble_test privateLower privateLower_named)
    (fun T => (T.q_nonneg 0).trans ((T.q_le_Q 0).trans T.Q_le_P)) private_blocks
    (fun _ _ h _ hr => privateTest_iff h hr)

end Noncomputability.Advances
end
end


/- Advances.Threshold.Classical -/
section
/-!
# Rational lower tests for Holevo information

Use a lower entropy estimate for the mean output, and upper entropy
estimates for the individual outputs of the very same ensemble.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity Nonadditivity Entropy
open CapacityPositivity.RationalMatrix (matrix)
open CapacityPositivity.EnsembleCode
open Filter Topology

namespace Threshold

def classicalLower (s : MatrixCode) (c : EnsembleCode.Code) (k : ℕ) : ℝ :=
  outputLower s (average s.1 c) k -
    ∑ i : Fin c.length, (c.get i).1.val * outputUpper s (Evaluate.normalize (s.1, (c.get i).2)) k

theorem classicalLower_named {α : Type} [Primcodable α]
    {s : α → MatrixCode} {c : α → EnsembleCode.Code} {k : α → ℕ}
    (hs : Computable s) (hc : Computable c) (hk : Computable k) :
    Named fun a => classicalLower (s a) (c a) (k a) := by
  have hd := Computable.fst.comp hs
  have hm := outputLower_named hs (average_rec.to_comp.comp hd hc) hk
  have hi : Computable (fun z : α × ℕ => item (c z.1) z.2) :=
    item_rec.to_comp.comp (hc.comp Computable.fst) Computable.snd
  have hp : Named (fun z : α × ℕ => (item (c z.1) z.2).1.val) :=
    ⟨_, Computable.fst.comp hi, fun _ => rfl⟩
  have ht := Evaluate.normalize_rec.to_comp.comp
    ((hd.comp Computable.fst).pair (Computable.snd.comp hi))
  have hu := outputUpper_named (hs.comp Computable.fst) ht (hk.comp Computable.fst)
  have hsum := Named.finSum (Primrec.list_length.to_comp.comp hc) (hp.mul hu)
  simpa only [classicalLower, item_get] using hm.sub hsum

def classicalTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : EnsembleCode.Code × ℕ) : Prop :=
  Valid s.1 w.1 ∧ (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 < classicalLower s w.1 w.2

private theorem classical_limit_test {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {x : ℝ} (hx : 0 ≤ x) {c : EnsembleCode.Code} (hc : Valid T.input c)
    {σ : Fin c.length → DensityMatrix (Fin T.input)} {ρ : DensityMatrix (Fin T.input)}
    (hσ : ∀ i, (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2)))
    (hρ : ρ.matrix = matrix T.input (average T.input c)) :
    x * Real.log 2 < (T.kraus.output ρ).vonNeumann -
      ∑ i, (c.get i).1.val * (T.kraus.output (σ i)).vonNeumann ↔
      ∃ k, x * logUpper k < classicalLower s c k := by
  apply strict_limit_test hx
  · intro k
    rw [classicalLower, he.dims.1]
    refine sub_le_sub (output_bounds he hρ k).1 (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (output_bounds he (hσ i) k).2 (hc.1 _ (c.get_mem i)).1
  · unfold classicalLower
    rw [he.dims.1]
    refine (output_limits he hρ).1.sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
    exact tendsto_const_nhds.mul (output_limits he (hσ i)).2

theorem classicalTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.c 0 ↔ ∃ w, classicalTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [code_iff]
  constructor
  · rintro ⟨c,σ,ρ,hc,hσ,hρ,h⟩
    obtain ⟨k,hk⟩ := (classical_limit_test he hx hc hσ hρ).mp h
    exact ⟨(c,k), by simpa only [he.dims.1] using hc, hk⟩
  · rintro ⟨⟨c,k⟩,hw⟩
    have hc : Valid T.input c := by simpa only [he.dims.1] using hw.1
    obtain ⟨σ,ρ,hσ,hρ⟩ := valid_states hc
    exact ⟨c,σ,ρ,hc,hσ,hρ, (classical_limit_test he hx hc hσ hρ).mpr ⟨k,hw.2⟩⟩

end Threshold

theorem classical_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.C :=
  Threshold.capacity Channel.C (fun T => T.c 0) Threshold.classicalTest
    (Threshold.ensemble_test Threshold.classicalLower Threshold.classicalLower_named)
    (fun T => (T.q_nonneg 0).trans ((T.q_le_Q 0).trans (T.Q_le_P.trans T.P_le_C)))
    Threshold.classical_blocks (fun _ _ h _ hr => Threshold.classicalTest_iff h hr)

end Noncomputability.Advances
end
end


/- Advances.Threshold.Unique -/
section
/-!
# Independence from the chosen Kraus representation

A single predicate on a matrix code and a rational threshold cannot
represent two different cuts. This applies to all rational thresholds,
including the noncanonical encodings of each rational.
-/

namespace Noncomputability.Advances

private theorem separating_fraction {x y : ℝ} (h : x < y) :
    ∃ r : Fraction, x < r.val ∧ r.val < y := by
  obtain ⟨q,hx,hy⟩ := exists_rat_btwn h
  obtain ⟨r,rfl⟩ := Fraction.rat_surjective q
  exact ⟨r,hx,hy⟩

theorem lower_cut_unique {F : Channel → ℝ}
    (cut : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < F T)
    {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    F T = F U := by
  obtain ⟨p,_,h⟩ := cut
  have same (r : Fraction) : r.val < F T ↔ r.val < F U :=
    (h _ _ hT r).symm.trans (h _ _ hU r)
  rcases lt_trichotomy (F T) (F U) with hlt | heq | hgt
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hlt
    exact (hr.not_ge ((same r).mpr hr').le).elim
  · exact heq
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hgt
    exact (hr.not_ge ((same r).mp hr').le).elim

theorem upper_cut_unique {F : Channel → ℝ}
    (cut : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ F T < r.val)
    {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    F T = F U := by
  obtain ⟨p,_,h⟩ := cut
  have same (r : Fraction) : F T < r.val ↔ F U < r.val :=
    (h _ _ hT r).symm.trans (h _ _ hU r)
  rcases lt_trichotomy (F T) (F U) with hlt | heq | hgt
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hlt
    exact (hr'.not_ge ((same r).mp hr).le).elim
  · exact heq
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hgt
    exact (hr'.not_ge ((same r).mpr hr).le).elim

end Noncomputability.Advances
end


/- Advances.Threshold.Cuts -/
section
/-!
# Uniform strict threshold searches

The four entry points are `Noncomputability.Advances.quantum_cut`,
`private_cut`, `classical_cut`, and `entropy_cut`. Each uses one
recursively enumerable predicate on pairs of channel and rational codes.
-/

namespace Noncomputability.Advances

/-- A shared rational Choi description fixes all four rates, even when
the two channels have different environment dimensions. -/
theorem rates_unique {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    T.Q = U.Q ∧ T.P = U.P ∧ T.C = U.C ∧ T.hInf = U.hInf :=
  ⟨lower_cut_unique (F := Channel.Q) quantum_cut hT hU,
    lower_cut_unique (F := Channel.P) private_cut hT hU,
    lower_cut_unique (F := Channel.C) classical_cut hT hU,
    upper_cut_unique (F := Channel.hInf) entropy_cut hT hU⟩

end Noncomputability.Advances
end



/- Advances.Oracle.Upper -/
section
/-! # Computing a real by asking the halting oracle about a rational grid -/
namespace Noncomputability.Advances
open Nat.Partrec Nat.Partrec.Code Encodable

/-- Compile a uniform semidecision procedure into programs with input zero. -/
theorem query_compiler {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ q : α → Code, Computable q ∧ ∀ a, ((q a).eval 0).Dom ↔ p a := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  refine ⟨fun a => Code.comp c (Code.const (encode a)),
    primrec₂_comp.to_comp.comp (Computable.const c) (primrec_const.to_comp.comp Computable.encode), ?_⟩
  intro a
  have e : (Code.comp c (Code.const (encode a))).eval 0 = c.eval (encode a) := by
    simp only [eval, eval_const]
    exact Part.bind_some _ (fun n => c.eval n)
  rw [e, hc]
  simp [Part.dom_iff_mem, Part.mem_assert_iff]

/-- Stop at the first grid point weakly above the target for a lower cut,
or strictly above it for an upper cut. No equality test on reals is needed. -/
theorem halting_grid {F : Channel → ℝ} (hF : ∀ T, 0 ≤ F T) (b : Bool)
    {p : MatrixCode × Fraction → Prop} (hp : REPred p)
    (cut : ∀ s T, Encodes s T → ∀ r : Fraction,
      p (s,r) ↔ if b then F T < r.val else r.val < F T) :
    HaltingApproximates F := by
  obtain ⟨q,hq,ok⟩ := query_compiler hp
  let ask := fun a : MatrixCode × ℕ × ℕ => q (a.1,a.2.2,0,a.2.1)
  refine ⟨ask, hq.comp (Computable.fst.pair ((Computable.snd.comp Computable.snd).pair
    ((Computable.const 0).pair (Computable.fst.comp Computable.snd)))), b, ?_⟩
  intro s T hs n
  have dn : 0 < (n : ℝ) + 1 := by positivity
  let stop (j : ℕ) := ((ask (s,n,j)).eval 0).Dom ↔ b = true
  have bounds (j : ℕ) :
      (stop j → F T ≤ (j : ℝ) / (n + 1)) ∧
      (¬stop j → (j : ℝ) / (n + 1) ≤ F T) := by
    simp only [stop, ask, ok, cut s T hs, Fraction.val_eq, Nat.cast_zero, sub_zero]
    cases b <;> simp <;> exact le_of_lt
  classical
  have exists_stop : ∃ j, stop j := by
    obtain ⟨j,hj⟩ := exists_nat_gt (F T * (n + 1))
    exact ⟨j, by_contra fun h => hj.not_ge ((div_le_iff₀ dn).mp ((bounds j).2 h))⟩
  let k := Nat.find exists_stop
  have last : stop k := Nat.find_spec exists_stop
  have prev : ∀ j < k, ¬stop j := fun _ h => Nat.find_min exists_stop h
  refine ⟨k,prev,last,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((bounds k).1 last))]
  cases hk : k with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    linarith [hF T, show 0 < 1 / ((n : ℝ) + 1) by positivity]
  | succ j =>
    have h := (bounds j).2 (prev j (by omega))
    rw [Nat.cast_succ, add_div]
    linarith

end Noncomputability.Advances
end


/- Advances.Oracle.Positive -/
section
/-! # Arbitrary accuracy from a halting oracle -/
namespace Noncomputability.Advances

theorem upper_degree :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf := by
  have q (T : Channel) := (T.q_nonneg 0).trans (T.q_le_Q 0)
  obtain ⟨_, hq, cq⟩ := quantum_cut
  obtain ⟨_, hp, cp⟩ := private_cut
  obtain ⟨_, hc, cc⟩ := classical_cut
  obtain ⟨_, hh, ch⟩ := entropy_cut
  exact ⟨halting_grid q false hq cq,
    halting_grid (fun T => (q T).trans T.Q_le_P) false hp cp,
    halting_grid (fun T => (q T).trans (T.Q_le_P.trans T.P_le_C)) false hc cc,
    halting_grid Channel.hInf_nonneg true hh ch⟩

end Noncomputability.Advances
end

open Noncomputability Noncomputability.Advances

theorem solution :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf :=
  @Noncomputability.Advances.upper_degree
