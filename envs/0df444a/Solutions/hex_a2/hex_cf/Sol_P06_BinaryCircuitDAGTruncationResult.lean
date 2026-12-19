-- Prove2me | solution 1 for P06_BinaryCircuitDAGTruncationResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T15:00:38.190685+00:00
-- url     : https://prove2.me/submissions/55ff4fe5-2975-404e-9bb9-9c713f1144e6

import Definitions.hex_28.hex_74.Def_P06_BinaryCircuitDAGTruncationModel

set_option autoImplicit false

namespace PitAuditCircuit

theorem layerAt_eq_scaled_coeff {s : Nat} (d : Nat) (c : Circuit s)
    (n : Nat) (hn : n < s) (k : Nat) (hk : k ≤ d) :
    layerAt d c n hn k = (evalScaledAt c n hn).coeff k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
      cases hgate : c ⟨n, hn⟩ with
      | zero =>
          rw [layerAt, evalScaledAt, hgate]
          simp
      | one =>
          rw [layerAt, evalScaledAt, hgate]
          simp [Polynomial.coeff_one]
      | input v =>
          rw [layerAt, evalScaledAt, hgate]
          by_cases hk0 : k = 0
          · subst k
            simp
          · by_cases hk1 : k = 1
            · subst k
              simp
            · have hne : ¬ 1 = k := fun h => hk1 h.symm
              simp [Polynomial.coeff_X, hne]
              exact hk1
      | add left right =>
          rw [layerAt, evalScaledAt, hgate]
          simp only [Polynomial.coeff_add]
          rw [ih left.val left.isLt (Nat.lt_trans left.isLt hn) k hk,
            ih right.val right.isLt (Nat.lt_trans right.isLt hn) k hk]
      | mul left right =>
          rw [layerAt, evalScaledAt, hgate]
          simp only [if_pos hk]
          rw [Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => Polynomial.coeff (evalScaledAt c left.val
                (Nat.lt_trans left.isLt hn)) i *
                Polynomial.coeff (evalScaledAt c right.val
                (Nat.lt_trans right.isLt hn)) j) k]
          apply Finset.sum_congr rfl
          intro j hj
          rw [ih left.val left.isLt (Nat.lt_trans left.isLt hn) j
              (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk),
            ih right.val right.isLt (Nat.lt_trans right.isLt hn) (k - j)
              (Nat.le_trans (Nat.sub_le _ _) hk)]

theorem layersThrough_eq_scaledCoefficientTruncation {s : Nat} (d : Nat)
    (c : Circuit s) (out : Fin s) :
    layersThrough d c out = scaledCoefficientTruncation d c out := by
  unfold layersThrough scaledCoefficientTruncation
  apply Finset.sum_congr rfl
  intro k hk
  exact layerAt_eq_scaled_coeff d c out.val out.isLt k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem polynomial_eq_homogeneousTruncation_iff (d : Nat) (p : Poly) :
    p - homogeneousTruncation d p = 0 ↔ p.totalDegree ≤ d := by
  constructor
  · intro hzero
    have hEq : p = homogeneousTruncation d p := sub_eq_zero.mp hzero
    have hsupport : ∀ m ∈ p.support, m.sum (fun _ e => e) ≤ d := by
      intro m hm
      by_contra hnot
      have hgt : d < m.sum (fun _ e => e) := Nat.lt_of_not_ge hnot
      have hcoeff : MvPolynomial.coeff m p ≠ 0 := by
        simpa [MvPolynomial.mem_support_iff] using hm
      have hcoeffEq := congrArg (MvPolynomial.coeff m) hEq
      simp only [homogeneousTruncation, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_homogeneousComponent] at hcoeffEq
      have hsumzero :
          (∑ k ∈ Finset.range (d + 1),
            if m.degree = k then MvPolynomial.coeff m p else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkBound : k ≤ d :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hne : m.degree ≠ k := by
          intro h
          have hsum : m.sum (fun _ e => e) = k := by
            change (∑ i ∈ m.support, m i) = k
            exact h
          have hcontra : d < k := by simpa [hsum] using hgt
          exact (Nat.not_lt_of_ge hkBound) hcontra
        simp [hne]
      rw [hsumzero] at hcoeffEq
      exact hcoeff (by simpa using hcoeffEq)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le hsupport
  · intro hdeg
    apply sub_eq_zero.mpr
    unfold homogeneousTruncation
    calc
      p = ∑ i ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent i p :=
        (MvPolynomial.sum_homogeneousComponent (φ := p)).symm
      _ = ∑ k ∈ Finset.range (d + 1),
          MvPolynomial.homogeneousComponent k p := by
        apply Finset.sum_subset
          (s₁ := Finset.range (p.totalDegree + 1))
          (s₂ := Finset.range (d + 1))
        · intro k hk
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hdeg))
        · intro k hk hnot
          have hgt : p.totalDegree < k := by
            have hn : p.totalDegree + 1 ≤ k := Nat.le_of_not_gt (by
              intro hh
              exact hnot (Finset.mem_range.mpr hh))
            exact Nat.lt_of_succ_le hn
          exact MvPolynomial.homogeneousComponent_eq_zero (φ := p) (n := k) hgt

theorem circuitLayerBudget_le {s : Nat} (d : Nat) (c : Circuit s) :
    circuitLayerBudget d c ≤ s * (2 * (d + 1) ^ 2) := by
  unfold circuitLayerBudget
  calc
    (∑ i ∈ Finset.univ, layerGateBudget d (c i)) ≤
        ∑ _i ∈ Finset.univ, 2 * (d + 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          cases c i <;> simp [layerGateBudget]
    _ = s * (2 * (d + 1) ^ 2) := by simp

lemma earlier_of_prior_gate {s d : Nat} {a b : BlockAddr s d}
    (h : a.gate.val < b.gate.val) : addrLt a b :=
  Or.inl h

lemma earlier_same_block_slot {s d : Nat} {a b : BlockAddr s d}
    (hgate : a.gate.val = b.gate.val)
    (hdegree : a.degree.val = b.degree.val)
    (hslot : a.slot.val < b.slot.val) : addrLt a b :=
  Or.inr ⟨hgate, Or.inr ⟨hdegree, hslot⟩⟩

theorem block_width_formula (d : Nat) :
    gateBlockWidth d = (d + 1) * (2 * (d + 1) + 1) := rfl

/-- The last output slot is in the block's range. -/

theorem output_slot_in_block (d : Nat) :
    2 * (d + 1) < layerWidth d := by
  simp [layerWidth]

/-- Each input circuit gate contributes a bounded, shared block; addresses
    are not duplicated when consumed by another block. -/

theorem fixed_block_gate_count {s : Nat} (d : Nat) :
    s * gateBlockWidth d = s * (d + 1) * (2 * (d + 1) + 1) := by
  simp [gateBlockWidth, layerWidth, Nat.mul_assoc]

/-- Each non-dummy wire of a fixed block points to a lexicographically
    earlier address. -/

theorem binaryLayerNode_refs_topological {s : Nat} (d : Nat)
    (c : Circuit s) (a : BlockAddr s d) :
    ∀ r ∈ nodeRefs (binaryLayerNode d c a), addrLt r a := by
  classical
  let D := d + 1
  cases hgate : c a.gate with
  | zero => simp [binaryLayerNode, hgate, nodeRefs]
  | one =>
      simp [binaryLayerNode, hgate, nodeRefs]
      split_ifs <;> simp [nodeRefs]
  | input v =>
      simp [binaryLayerNode, hgate, nodeRefs]
      split_ifs <;> simp [nodeRefs]
  | add l r =>
      intro v hv
      by_cases hout : a.slot.val = 2 * D
      · simp [binaryLayerNode, hgate, hout, D, nodeRefs] at hv
        rcases hv with hv | hv
        · subst v
          apply earlier_of_prior_gate
          exact l.isLt
        · subst v
          apply earlier_of_prior_gate
          exact r.isLt
      · simp [binaryLayerNode, hgate, hout, D, nodeRefs] at hv
  | mul l r =>
      intro v hv
      let q := a.slot.val
      by_cases hq : q < D
      · by_cases hk : q ≤ a.degree.val
        · simp [binaryLayerNode, hgate, D, q, hq, hk, nodeRefs] at hv
          rcases hv with hv | hv
          · subst v
            apply earlier_of_prior_gate
            exact l.isLt
          · subst v
            apply earlier_of_prior_gate
            exact r.isLt
        · simp [binaryLayerNode, hgate, D, q, hq, hk, nodeRefs] at hv
      · by_cases hq2 : q < 2 * D
        · by_cases hj : q - D = 0
          · simp [binaryLayerNode, hgate, D, q, hq, hq2, hj, nodeRefs] at hv
            subst v
            apply earlier_same_block_slot <;> try rfl
            simp [blockAddr]
            omega
          · simp [binaryLayerNode, hgate, D, q, hq, hq2, hj, nodeRefs] at hv
            rcases hv with hv | hv
            · subst v
              apply earlier_same_block_slot <;> try rfl
              simp [blockAddr]
              omega
            · subst v
              apply earlier_same_block_slot <;> try rfl
              simp [blockAddr]
              omega
        · by_cases hq3 : q = 2 * D
          · have hqval : a.slot.val = 2 * D := by simpa [q, D] using hq3
            have hD : ¬ 2 * (d + 1) < d + 1 := by omega
            simp [binaryLayerNode, hgate, D, hqval, hD, nodeRefs] at hv
            subst v
            apply earlier_same_block_slot <;> try rfl
            simp [blockAddr]
            omega
          · simp [binaryLayerNode, hgate, D, q, hq, hq2, hq3, nodeRefs] at hv

/-- Address ranks increase with the slot inside a fixed gate and degree. -/

theorem blockRank_slot_mono {s d : Nat} (a b : BlockAddr s d)
    (hgate : a.gate = b.gate) (hdegree : a.degree = b.degree)
    (hslot : a.slot.val < b.slot.val) :
    blockRank a < blockRank b := by
  have hg : a.gate.val = b.gate.val := congrArg Fin.val hgate
  have hd : a.degree.val = b.degree.val := congrArg Fin.val hdegree
  simp only [blockRank, hg, hd]
  omega


/-- The semantic interpretation of a shared address is precisely its
    homogeneous layer.  Convolution nodes are expanded at interpretation. -/

theorem sharedLayerDAG_semantics {s : Nat} (d : Nat) (c : Circuit s)
    (a : LayerAddr s d) : evalLayerAddr d c a =
      layerAt d c a.gate.val a.gate.isLt a.degree.val := rfl

/-- Number of shared layer addresses.  This includes the empty circuit and
    degree zero without a special case. -/

theorem sharedLayerDAG_size_bound (s d : Nat) :
    sharedLayerDAGSize s d ≤ s * (d + 1) := Nat.le_refl _
/-- The output of the layer table is exactly the truncated scaled evaluation. -/

theorem outputLayers_eq_coefficients {s : Nat} (d : Nat)
    (c : Circuit s) (out : Fin s) :
    layersThrough d c out = scaledCoefficientTruncation d c out :=
  layersThrough_eq_scaledCoefficientTruncation d c out


/-- Each convolution macro has at most `(d+1)^2` product terms and at most
    `(d+1)^2` additions in the naive binary sum. Add-gate layers require one
    addition each; this conservative per-original-gate bound covers both. -/

theorem expandedGateBudget_le (d : Nat) (g : Gate 1) :
    expandedGateBudget d g ≤ 2 * (d + 1) ^ 2 := by
  cases g <;> simp [expandedGateBudget]

/-- For an `s`-gate source, explicitly expanding all convolution macros costs
    at most `2*s*(d+1)^2` binary arithmetic gates.  References in the table
    are shared and are not copied. -/

theorem expandedDAG_gate_bound {s : Nat} (d : Nat) (c : Circuit s) :
    circuitLayerBudget d c ≤ 2 * s * (d + 1) ^ 2 := by
  have h := circuitLayerBudget_le d c
  unfold circuitLayerBudget at h ⊢
  calc
    (∑ i ∈ Finset.univ, layerGateBudget d (c i)) ≤ s * (2 * (d + 1) ^ 2) := h
    _ = 2 * s * (d + 1) ^ 2 := by ring

lemma blockOffset_lt {s d : Nat} (a : BlockAddr s d) :
    a.degree.val * layerWidth d + a.slot.val < gateBlockWidth d := by
  have hdegree : a.degree.val + 1 ≤ d + 1 := Nat.succ_le_of_lt a.degree.isLt
  have hslot : a.slot.val < layerWidth d := a.slot.isLt
  calc
    a.degree.val * layerWidth d + a.slot.val <
        a.degree.val * layerWidth d + layerWidth d :=
      Nat.add_lt_add_left hslot _
    _ = (a.degree.val + 1) * layerWidth d := by
      rw [Nat.add_mul]
      simp
    _ ≤ (d + 1) * layerWidth d :=
      Nat.mul_le_mul_right (layerWidth d) hdegree

theorem addrLt_blockRank_lt {s d : Nat} {a b : BlockAddr s d}
    (h : addrLt a b) : blockRank a < blockRank b := by
  rcases h with hgate | ⟨hgate, hrest⟩
  · have hwidth : 0 < gateBlockWidth d := by
      unfold gateBlockWidth layerWidth
      positivity
    have hoff := blockOffset_lt a
    have hstep : a.gate.val + 1 ≤ b.gate.val := by omega
    have hA : a.gate.val * gateBlockWidth d +
        (a.degree.val * layerWidth d + a.slot.val) <
        (a.gate.val + 1) * gateBlockWidth d := by
      calc
        _ < a.gate.val * gateBlockWidth d + gateBlockWidth d :=
          Nat.add_lt_add_left hoff _
        _ = (a.gate.val + 1) * gateBlockWidth d := by
          rw [Nat.add_mul]
          simp
    have hB : (a.gate.val + 1) * gateBlockWidth d ≤
        b.gate.val * gateBlockWidth d :=
      Nat.mul_le_mul_right _ hstep
    simp only [blockRank]
    omega
  · rcases hrest with hdegree | ⟨hdegree, hslot⟩
    · have hslotA : a.slot.val < layerWidth d := a.slot.isLt
      have hstep : a.degree.val + 1 ≤ b.degree.val := by omega
      have hoff : a.degree.val * layerWidth d + a.slot.val <
          (a.degree.val + 1) * layerWidth d := by
        calc
          _ < a.degree.val * layerWidth d + layerWidth d :=
            Nat.add_lt_add_left hslotA _
          _ = (a.degree.val + 1) * layerWidth d := by
            rw [Nat.add_mul]
            simp
      have hdeg : (a.degree.val + 1) * layerWidth d ≤
          b.degree.val * layerWidth d :=
        Nat.mul_le_mul_right _ hstep
      simp only [blockRank]
      rw [hgate]
      omega
    · have hg : a.gate = b.gate := Fin.ext hgate
      have hd : a.degree = b.degree := Fin.ext hdegree
      have hs : a.slot.val < b.slot.val := hslot
      simp [blockRank, hg, hd]
      omega

theorem binaryLayerNode_refs_rank_lt {s : Nat} (d : Nat) (c : Circuit s)
    (a : BlockAddr s d) (r : BlockAddr s d)
    (h : r ∈ nodeRefs (binaryLayerNode d c a)) :
    blockRank r < blockRank a :=
  addrLt_blockRank_lt (binaryLayerNode_refs_topological d c a r h)

theorem evalBinaryAddress_stable {s : Nat} (d : Nat) (c : Circuit s)
    (r : Nat) (a : BlockAddr s d) (ha : blockRank a = r) :
    ∀ n m, r < n → r < m →
      evalBinaryAddress d c n a = evalBinaryAddress d c m a := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
      intro n m hn hm
      cases n with
      | zero => omega
      | succ n =>
          cases m with
          | zero => omega
          | succ m =>
              have hna : blockRank a < n + 1 := by omega
              have hma : blockRank a < m + 1 := by omega
              have en :
                  evalBinaryAddress d c (n + 1) a =
                    match binaryLayerNode d c a with
                    | .zero => 0
                    | .one => 1
                    | .input v => MvPolynomial.X v
                    | .wire src => evalBinaryAddress d c n src
                    | .add left right =>
                        evalBinaryAddress d c n left + evalBinaryAddress d c n right
                    | .mul left right =>
                        evalBinaryAddress d c n left * evalBinaryAddress d c n right := by
                simp [evalBinaryAddress, hna] <;> rfl
              have em :
                  evalBinaryAddress d c (m + 1) a =
                    match binaryLayerNode d c a with
                    | .zero => 0
                    | .one => 1
                    | .input v => MvPolynomial.X v
                    | .wire src => evalBinaryAddress d c m src
                    | .add left right =>
                        evalBinaryAddress d c m left + evalBinaryAddress d c m right
                    | .mul left right =>
                        evalBinaryAddress d c m left * evalBinaryAddress d c m right := by
                simp [evalBinaryAddress, hma] <;> rfl
              rw [en, em]
              cases hnode : binaryLayerNode d c a with
              | zero => rfl
              | one => rfl
              | input v => rfl
              | wire src =>
                  have hmem : src ∈ nodeRefs (binaryLayerNode d c a) := by
                    simp [hnode, nodeRefs]
                  have hsrc := binaryLayerNode_refs_rank_lt d c a src hmem
                  have hsrcR : blockRank src < r := by omega
                  have hc1 : blockRank src < n := by omega
                  have hc2 : blockRank src < m := by omega
                  exact ih (blockRank src) hsrcR src rfl n m hc1 hc2
              | add left right =>
                  have hleft : left ∈ nodeRefs (binaryLayerNode d c a) := by
                    simp [hnode, nodeRefs]
                  have hright : right ∈ nodeRefs (binaryLayerNode d c a) := by
                    simp [hnode, nodeRefs]
                  have hleftRank := binaryLayerNode_refs_rank_lt d c a left hleft
                  have hrightRank := binaryLayerNode_refs_rank_lt d c a right hright
                  have hleftR : blockRank left < r := by omega
                  have hrightR : blockRank right < r := by omega
                  have hl1 : blockRank left < n := by omega
                  have hl2 : blockRank left < m := by omega
                  have hr1 : blockRank right < n := by omega
                  have hr2 : blockRank right < m := by omega
                  simp only
                  rw [ih (blockRank left) hleftR left rfl n m hl1 hl2,
                    ih (blockRank right) hrightR right rfl n m hr1 hr2]
              | mul left right =>
                  have hleft : left ∈ nodeRefs (binaryLayerNode d c a) := by
                    simp [hnode, nodeRefs]
                  have hright : right ∈ nodeRefs (binaryLayerNode d c a) := by
                    simp [hnode, nodeRefs]
                  have hleftRank := binaryLayerNode_refs_rank_lt d c a left hleft
                  have hrightRank := binaryLayerNode_refs_rank_lt d c a right hright
                  have hleftR : blockRank left < r := by omega
                  have hrightR : blockRank right < r := by omega
                  have hl1 : blockRank left < n := by omega
                  have hl2 : blockRank left < m := by omega
                  have hr1 : blockRank right < n := by omega
                  have hr2 : blockRank right < m := by omega
                  simp only
                  rw [ih (blockRank left) hleftR left rfl n m hl1 hl2,
                    ih (blockRank right) hrightR right rfl n m hr1 hr2]

theorem evalBinaryAddress_node
    {s : Nat} (d : Nat) (c : Circuit s) (a : BlockAddr s d) :
      evalBinaryAddress d c (blockRank a + 1) a =
        match binaryLayerNode d c a with
        | .zero => 0
        | .one => 1
        | .input v => MvPolynomial.X v
        | .wire src => evalBinaryAddress d c (blockRank a) src
        | .add left right =>
            evalBinaryAddress d c (blockRank a) left +
              evalBinaryAddress d c (blockRank a) right
        | .mul left right =>
            evalBinaryAddress d c (blockRank a) left *
              evalBinaryAddress d c (blockRank a) right := by
  simp [evalBinaryAddress] <;> rfl

theorem evalBinaryAddress_nodeCanonical
    {s : Nat} (d : Nat) (c : Circuit s) (a : BlockAddr s d) :
    evalBinaryAddress d c (blockRank a + 1) a =
      match binaryLayerNode d c a with
      | .zero => 0
      | .one => 1
      | .input v => MvPolynomial.X v
      | .wire src => evalBinaryAddress d c (blockRank src + 1) src
      | .add left right =>
          evalBinaryAddress d c (blockRank left + 1) left +
            evalBinaryAddress d c (blockRank right + 1) right
      | .mul left right =>
          evalBinaryAddress d c (blockRank left + 1) left *
            evalBinaryAddress d c (blockRank right + 1) right := by
  rw [evalBinaryAddress_node]
  cases hnode : binaryLayerNode d c a with
  | zero => rfl
  | one => rfl
  | input v => rfl
  | wire src =>
      have hmem : src ∈ nodeRefs (binaryLayerNode d c a) := by simp [hnode, nodeRefs]
      have hrank := binaryLayerNode_refs_rank_lt d c a src hmem
      have hstable := evalBinaryAddress_stable d c (blockRank src) src rfl
        (blockRank a) (blockRank src + 1) (by omega) (by omega)
      simpa using hstable
  | add left right =>
      have hleft : left ∈ nodeRefs (binaryLayerNode d c a) := by simp [hnode, nodeRefs]
      have hright : right ∈ nodeRefs (binaryLayerNode d c a) := by simp [hnode, nodeRefs]
      have hleftRank := binaryLayerNode_refs_rank_lt d c a left hleft
      have hrightRank := binaryLayerNode_refs_rank_lt d c a right hright
      have hleftStable := evalBinaryAddress_stable d c (blockRank left) left rfl
        (blockRank a) (blockRank left + 1) (by omega) (by omega)
      have hrightStable := evalBinaryAddress_stable d c (blockRank right) right rfl
        (blockRank a) (blockRank right + 1) (by omega) (by omega)
      simp only
      rw [hleftStable, hrightStable]
  | mul left right =>
      have hleft : left ∈ nodeRefs (binaryLayerNode d c a) := by simp [hnode, nodeRefs]
      have hright : right ∈ nodeRefs (binaryLayerNode d c a) := by simp [hnode, nodeRefs]
      have hleftRank := binaryLayerNode_refs_rank_lt d c a left hleft
      have hrightRank := binaryLayerNode_refs_rank_lt d c a right hright
      have hleftStable := evalBinaryAddress_stable d c (blockRank left) left rfl
        (blockRank a) (blockRank left + 1) (by omega) (by omega)
      have hrightStable := evalBinaryAddress_stable d c (blockRank right) right rfl
        (blockRank a) (blockRank right + 1) (by omega) (by omega)
      simp only
      rw [hleftStable, hrightStable]

theorem blockArithmeticGateCount_le {s : Nat} (d : Nat) (c : Circuit s) (i : Fin s) :
    blockArithmeticGateCount d c i ≤ 3 * (d + 1) ^ 2 := by
  unfold blockArithmeticGateCount
  calc
    _ ≤ (Finset.univ : Finset (Fin (d + 1) × Fin (layerWidth d))).card :=
      Finset.card_filter_le _ _
    _ = (d + 1) * layerWidth d := by simp
    _ ≤ 3 * (d + 1) ^ 2 := by
      simp only [layerWidth]
      nlinarith [Nat.zero_le d, Nat.zero_le (d * d)]

/-- In particular, each original multiplication gate expands to at most
    `3(d+1)^2` actual binary add/mul nodes in its own address block. This is a
    graph-node count, not a bit encoding or time bound. -/

theorem multiplicationBlock_actualGate_bound {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (l r : Fin i.val)
    (_hgate : c i = .mul l r) :
    blockArithmeticGateCount d c i ≤ 3 * (d + 1) ^ 2 :=
  blockArithmeticGateCount_le d c i


/-- The finite address table has one shared address per (source gate, degree,
    slot). The semantic coefficient table remains `layerAt`. -/

theorem zero_output_node {s d : Nat} (c : Circuit s) (i : Fin s)
    (hgate : c i = .zero) (k : Fin (d + 1)) :
    binaryLayerNode d c (outputAddress i k) = .zero := by
  simp [binaryLayerNode, outputAddress, hgate]

theorem one_output_node {s d : Nat} (c : Circuit s) (i : Fin s)
    (hgate : c i = .one) (k : Fin (d + 1)) :
    binaryLayerNode d c (outputAddress i k) =
      if k.val = 0 then .one else .zero := by
  simp [binaryLayerNode, outputAddress, hgate]

theorem input_output_node {s d : Nat} (c : Circuit s) (i : Fin s)
    (v : Nat) (hgate : c i = .input v) (k : Fin (d + 1)) :
    binaryLayerNode d c (outputAddress i k) =
      if k.val = 1 then .input v else .zero := by
  have hdegree : (outputAddress i k).degree.val = k.val := rfl
  have hslot : (outputAddress i k).slot.val = 2 * (d + 1) := rfl
  simp [binaryLayerNode, outputAddress, hgate, hdegree, hslot] <;> rfl

theorem zero_output_layerAt {s : Nat} (d : Nat) (c : Circuit s)
    (i : Fin s) (hgate : c i = .zero) (k : Fin (d + 1)) :
    evalBinaryAddress d c
      (blockRank (outputAddress i k) + 1) (outputAddress i k) =
      layerAt d c i.val i.isLt k.val := by
  rw [evalBinaryAddress_nodeCanonical, zero_output_node c i hgate k]
  simp [layerAt, hgate]

theorem one_output_layerAt {s : Nat} (d : Nat) (c : Circuit s)
    (i : Fin s) (hgate : c i = .one) (k : Fin (d + 1)) :
    evalBinaryAddress d c
      (blockRank (outputAddress i k) + 1) (outputAddress i k) =
      layerAt d c i.val i.isLt k.val := by
  rw [evalBinaryAddress_nodeCanonical, one_output_node c i hgate k]
  simp [layerAt, hgate] <;> split_ifs <;> rfl

theorem input_output_layerAt {s : Nat} (d : Nat) (c : Circuit s)
    (i : Fin s) (v : Nat) (hgate : c i = .input v) (k : Fin (d + 1)) :
    evalBinaryAddress d c
      (blockRank (outputAddress i k) + 1) (outputAddress i k) =
      layerAt d c i.val i.isLt k.val := by
  rw [evalBinaryAddress_nodeCanonical, input_output_node c i v hgate k]
  simp [layerAt, hgate] <;> split_ifs <;> rfl

theorem multiplication_product_slot_eval {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .mul l r)
    (q : Nat) (hq : q < d + 1) (hqk : q ≤ k.val)
    (hrem : k.val - q < d + 1) :
    evalBinaryAddress d c
        (blockRank (productSlotAddress i k q hq) + 1)
        (productSlotAddress i k q hq) =
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ⟨q, hq⟩) + 1)
        (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ⟨q, hq⟩) *
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ ⟨k.val - q, hrem⟩) + 1)
        (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ ⟨k.val - q, hrem⟩) := by
  rw [evalBinaryAddress_nodeCanonical]
  simp [binaryLayerNode, hgate, productSlotAddress, blockAddr,
    outputAddress, hq, hqk, hrem, layerWidth]

theorem multiplication_product_slot_layerAt {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .mul l r)
    (q : Nat) (hq : q < d + 1) (hqk : q ≤ k.val)
    (hrem : k.val - q < d + 1)
    (hleft : evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ⟨q, hq⟩) + 1)
        (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ⟨q, hq⟩) =
        layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) q)
    (hright : evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ ⟨k.val - q, hrem⟩) + 1)
        (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ ⟨k.val - q, hrem⟩) =
        layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) (k.val - q)) :
    evalBinaryAddress d c
        (blockRank (productSlotAddress i k q hq) + 1)
        (productSlotAddress i k q hq) =
      layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) q *
        layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) (k.val - q) := by
  rw [multiplication_product_slot_eval d c i k l r hgate q hq hqk hrem,
    hleft, hright]

theorem multiplication_product_slot_eval_conditional {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .mul l r)
    (q : Nat) (hq : q < d + 1) :
    evalBinaryAddress d c
      (blockRank (productSlotAddress i k q hq) + 1)
      (productSlotAddress i k q hq) =
    outputProductTerm (s := s) (d := d) c
      ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩
      ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k q := by
  by_cases hqk : q ≤ k.val
  · have hrem : k.val - q < d + 1 := by omega
    simp [outputProductTerm, hq, hqk]
    exact multiplication_product_slot_eval d c i k l r hgate q hq hqk hrem
  · rw [evalBinaryAddress_nodeCanonical]
    simp [outputProductTerm, hq, hqk, binaryLayerNode, hgate,
      productSlotAddress, blockAddr, layerWidth]

theorem multiplication_prefix_slot_eval {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .mul l r)
    (j : Nat) (hj : j ≤ d) (hjk : j ≤ k.val) :
    evalBinaryAddress d c
      (blockRank (prefixSlotAddress i k j hj) + 1)
      (prefixSlotAddress i k j hj) =
      ∑ q ∈ Finset.range (j + 1),
        outputProductTerm (s := s) (d := d) c
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k q := by
  induction j with
  | zero =>
      have hrec :
          evalBinaryAddress d c
            (blockRank (prefixSlotAddress i k 0 hj) + 1)
            (prefixSlotAddress i k 0 hj) =
          evalBinaryAddress d c
            (blockRank (productSlotAddress i k 0 (by omega)) + 1)
            (productSlotAddress i k 0 (by omega)) := by
        have houter : ¬ (d + 1 ≤ d) := by omega
        have hinner : d + 1 < 2 * (d + 1) := by omega
        rw [evalBinaryAddress_nodeCanonical]
        simp [binaryLayerNode, hgate, prefixSlotAddress,
          productSlotAddress, blockAddr, layerWidth, houter, hinner]
      rw [hrec, multiplication_product_slot_eval_conditional d c i k l r
        hgate 0 (by omega)]
      simp [Finset.sum_range_succ, outputProductTerm]
  | succ j ih =>
      have hprev : j ≤ d := by omega
      have hprevk : j ≤ k.val := by omega
      have hrec :
          evalBinaryAddress d c
            (blockRank (prefixSlotAddress i k (j + 1) hj) + 1)
            (prefixSlotAddress i k (j + 1) hj) =
          evalBinaryAddress d c
            (blockRank (prefixSlotAddress i k j hprev) + 1)
            (prefixSlotAddress i k j hprev) +
          evalBinaryAddress d c
            (blockRank (productSlotAddress i k (j + 1) (by omega)) + 1)
            (productSlotAddress i k (j + 1) (by omega)) := by
        have houter : ¬ (d + 1 + (j + 1) ≤ d) := by omega
        have hinner : d + 1 + (j + 1) < 2 * (d + 1) := by omega
        rw [evalBinaryAddress_nodeCanonical]
        simp [binaryLayerNode, hgate, prefixSlotAddress,
          productSlotAddress, blockAddr, layerWidth, houter, hinner]
      rw [hrec, ih hprev hprevk,
        multiplication_product_slot_eval_conditional d c i k l r
          hgate (j + 1) (by omega)]
      simp [Finset.sum_range_succ]

theorem multiplication_output_eval_prefix {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .mul l r) :
    evalBinaryAddress d c
      (blockRank (outputAddress (s := s) (d := d) i k) + 1)
      (outputAddress (s := s) (d := d) i k) =
      ∑ q ∈ Finset.range (k.val + 1),
        outputProductTerm (s := s) (d := d) c
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k q := by
  have hwire :
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d) i k) + 1)
        (outputAddress (s := s) (d := d) i k) =
      evalBinaryAddress d c
        (blockRank (prefixSlotAddress i k k.val (by omega)) + 1)
            (prefixSlotAddress i k k.val (by omega)) := by
    have hD : ¬ 2 * (d + 1) ≤ d := by omega
    rw [evalBinaryAddress_nodeCanonical]
    simp [binaryLayerNode, hgate, outputAddress, prefixSlotAddress,
      blockAddr, layerWidth, hD]
  rw [hwire]
  exact multiplication_prefix_slot_eval d c i k l r hgate k.val
    (by omega) (by omega)

theorem multiplication_output_layerAt_of_children {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .mul l r)
    (hleft : ∀ q (hq : q < d + 1),
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ⟨q, hq⟩) + 1)
        (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ⟨q, hq⟩) =
        layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) q)
    (hright : ∀ q (hq : q < d + 1),
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ ⟨q, hq⟩) + 1)
        (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ ⟨q, hq⟩) =
        layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) q) :
    evalBinaryAddress d c
      (blockRank (outputAddress (s := s) (d := d) i k) + 1)
      (outputAddress (s := s) (d := d) i k) =
      layerAt d c i.val i.isLt k.val := by
  have hsum :
      (∑ q ∈ Finset.range (k.val + 1),
        outputProductTerm (s := s) (d := d) c
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k q) =
      ∑ q ∈ Finset.range (k.val + 1),
        layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) q *
          layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) (k.val - q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqlt : q < d + 1 := by
      have hq' := Finset.mem_range.mp hq
      omega
    have hqle : q ≤ k.val := by
      have hq' := Finset.mem_range.mp hq
      omega
    have hrem : k.val - q < d + 1 := by omega
    simp [outputProductTerm, hqlt, hqle,
      hleft q hqlt, hright (k.val - q) hrem]
  have hk : k.val ≤ d := by omega
  have hlayer :
      layerAt d c i.val i.isLt k.val =
      ∑ q ∈ Finset.range (k.val + 1),
        layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) q *
          layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) (k.val - q) := by
    rw [layerAt]
    simp only [hgate, if_pos hk]
  calc
    _ = ∑ q ∈ Finset.range (k.val + 1),
        outputProductTerm (s := s) (d := d) c
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k q :=
      multiplication_output_eval_prefix d c i k l r hgate
    _ = ∑ q ∈ Finset.range (k.val + 1),
        layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) q *
          layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) (k.val - q) := hsum
    _ = layerAt d c i.val i.isLt k.val := hlayer.symm

theorem addition_output_layerAt_of_children {s : Nat} (d : Nat)
    (c : Circuit s) (i : Fin s) (k : Fin (d + 1))
    (l r : Fin i.val) (hgate : c i = .add l r)
    (hleft : evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ k) + 1)
        (outputAddress (s := s) (d := d)
          ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ k) =
        layerAt d c l.val (Nat.lt_trans l.isLt i.isLt) k.val)
    (hright : evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k) + 1)
        (outputAddress (s := s) (d := d)
          ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k) =
        layerAt d c r.val (Nat.lt_trans r.isLt i.isLt) k.val) :
    evalBinaryAddress d c
      (blockRank (outputAddress (s := s) (d := d) i k) + 1)
      (outputAddress (s := s) (d := d) i k) =
      layerAt d c i.val i.isLt k.val := by
  rw [evalBinaryAddress_nodeCanonical]
  simp [binaryLayerNode, hgate, outputAddress, blockAddr, layerWidth]
  rw [layerAt, hgate]
  simp only
  have hleft' := by simpa [outputAddress, blockAddr] using hleft
  have hright' := by simpa [outputAddress, blockAddr] using hright
  exact congrArg₂ (fun x y : Poly => x + y) hleft' hright'

theorem binaryOutput_semantics_aux {s : Nat} (d : Nat) (c : Circuit s) :
    ∀ n (hn : n < s) (k : Fin (d + 1)),
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d) ⟨n, hn⟩ k) + 1)
        (outputAddress (s := s) (d := d) ⟨n, hn⟩ k) =
      layerAt d c n hn k.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn k
      let i : Fin s := ⟨n, hn⟩
      cases hgate : c i with
      | zero =>
          simpa [i] using zero_output_layerAt d c i hgate k
      | one =>
          simpa [i] using one_output_layerAt d c i hgate k
      | input v =>
          simpa [i] using input_output_layerAt d c i v hgate k
      | add l r =>
          have hleft : ∀ q (hq : q < d + 1),
              evalBinaryAddress d c
                (blockRank (outputAddress (s := s) (d := d)
                  ⟨l.val, Nat.lt_trans l.isLt hn⟩ ⟨q, hq⟩) + 1)
                (outputAddress (s := s) (d := d)
                  ⟨l.val, Nat.lt_trans l.isLt hn⟩ ⟨q, hq⟩) =
              layerAt d c l.val (Nat.lt_trans l.isLt hn) q := by
            intro q hq
            exact ih l.val l.isLt (Nat.lt_trans l.isLt hn) ⟨q, hq⟩
          have hright : ∀ q (hq : q < d + 1),
              evalBinaryAddress d c
                (blockRank (outputAddress (s := s) (d := d)
                  ⟨r.val, Nat.lt_trans r.isLt hn⟩ ⟨q, hq⟩) + 1)
                (outputAddress (s := s) (d := d)
                  ⟨r.val, Nat.lt_trans r.isLt hn⟩ ⟨q, hq⟩) =
              layerAt d c r.val (Nat.lt_trans r.isLt hn) q := by
            intro q hq
            exact ih r.val r.isLt (Nat.lt_trans r.isLt hn) ⟨q, hq⟩
          exact addition_output_layerAt_of_children d c i k l r
            (by simpa [i] using hgate)
            (hleft k.val k.isLt) (hright k.val k.isLt)
      | mul l r =>
          have hleft : ∀ q (hq : q < d + 1),
              evalBinaryAddress d c
                (blockRank (outputAddress (s := s) (d := d)
                  ⟨l.val, Nat.lt_trans l.isLt hn⟩ ⟨q, hq⟩) + 1)
                (outputAddress (s := s) (d := d)
                  ⟨l.val, Nat.lt_trans l.isLt hn⟩ ⟨q, hq⟩) =
              layerAt d c l.val (Nat.lt_trans l.isLt hn) q := by
            intro q hq
            exact ih l.val l.isLt (Nat.lt_trans l.isLt hn) ⟨q, hq⟩
          have hright : ∀ q (hq : q < d + 1),
              evalBinaryAddress d c
                (blockRank (outputAddress (s := s) (d := d)
                  ⟨r.val, Nat.lt_trans r.isLt hn⟩ ⟨q, hq⟩) + 1)
                (outputAddress (s := s) (d := d)
                  ⟨r.val, Nat.lt_trans r.isLt hn⟩ ⟨q, hq⟩) =
              layerAt d c r.val (Nat.lt_trans r.isLt hn) q := by
            intro q hq
            exact ih r.val r.isLt (Nat.lt_trans r.isLt hn) ⟨q, hq⟩
          exact multiplication_output_layerAt_of_children d c i k l r
            (by simpa [i] using hgate) hleft hright

theorem binaryOutput_semantics {s : Nat} (d : Nat) (c : Circuit s)
    (i : Fin s) (k : Fin (d + 1)) :
    evalBinaryAddress d c
      (blockRank (outputAddress (s := s) (d := d) i k) + 1)
      (outputAddress (s := s) (d := d) i k) =
      layerAt d c i.val i.isLt k.val :=
  binaryOutput_semantics_aux d c i.val i.isLt k

/-- Formal release bundle: semantic correctness of the output addresses,
    strict rank decrease on every reference edge, and the arithmetic-node
    count bound per original gate block. The count is a mathematical graph
    bound, not an encoding-size or running-time claim. -/

theorem binaryCircuitDAG_release {s : Nat} (d : Nat) (c : Circuit s) :
    (∀ i : Fin s, ∀ k : Fin (d + 1),
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d) i k) + 1)
        (outputAddress (s := s) (d := d) i k) =
        layerAt d c i.val i.isLt k.val) ∧
    (∀ a : BlockAddr s d, ∀ r : BlockAddr s d,
      r ∈ nodeRefs (binaryLayerNode d c a) →
      blockRank r < blockRank a) ∧
    (∀ i : Fin s,
      blockArithmeticGateCount d c i ≤ 3 * (d + 1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k
    exact binaryOutput_semantics d c i k
  · intro a r href
    exact binaryLayerNode_refs_rank_lt d c a r href
  · intro i
    exact blockArithmeticGateCount_le d c i

end PitAuditCircuit

theorem solution {s : Nat} (d : Nat) (c : PitAuditCircuit.Circuit s) :
    (∀ i : Fin s, ∀ k : Fin (d + 1),
      PitAuditCircuit.evalBinaryAddress d c
        (PitAuditCircuit.blockRank
          (PitAuditCircuit.outputAddress (s := s) (d := d) i k) + 1)
        (PitAuditCircuit.outputAddress (s := s) (d := d) i k) =
        PitAuditCircuit.layerAt d c i.val i.isLt k.val) ∧
    (∀ a : PitAuditCircuit.BlockAddr s d, ∀ r : PitAuditCircuit.BlockAddr s d,
      r ∈ PitAuditCircuit.nodeRefs (PitAuditCircuit.binaryLayerNode d c a) →
      PitAuditCircuit.blockRank r < PitAuditCircuit.blockRank a) ∧
    (∀ i : Fin s,
      PitAuditCircuit.blockArithmeticGateCount d c i ≤ 3 * (d + 1) ^ 2) :=
  PitAuditCircuit.binaryCircuitDAG_release d c

namespace PitAuditCircuit

def addInputCircuit : Circuit 3 := fun i =>
  if h : i.val = 2 then
    .add ⟨0, by omega⟩ ⟨1, by omega⟩
  else .input i.val

def mulInputCircuit : Circuit 3 := fun i =>
  if h : i.val = 2 then
    .mul ⟨0, by omega⟩ ⟨1, by omega⟩
  else .input i.val
def emptyCircuit : Circuit 0 := fun i => Fin.elim0 i

example : True := by
  have _h := _root_.solution (s := 0) 0 emptyCircuit
  trivial

example : evalBinaryAddress 0 addInputCircuit
    (blockRank (outputAddress (s := 3) (d := 0) ⟨2, by omega⟩ ⟨0, by omega⟩) + 1)
    (outputAddress (s := 3) (d := 0) ⟨2, by omega⟩ ⟨0, by omega⟩) = 0 := by
  rw [binaryOutput_semantics]
  simp [layerAt, addInputCircuit]

example : evalBinaryAddress 1 addInputCircuit
    (blockRank (outputAddress (s := 3) (d := 1) ⟨2, by omega⟩ ⟨1, by omega⟩) + 1)
    (outputAddress (s := 3) (d := 1) ⟨2, by omega⟩ ⟨1, by omega⟩) =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [binaryOutput_semantics]
  simp [layerAt, addInputCircuit]

example : evalBinaryAddress 0 mulInputCircuit
    (blockRank (outputAddress (s := 3) (d := 0) ⟨2, by omega⟩ ⟨0, by omega⟩) + 1)
    (outputAddress (s := 3) (d := 0) ⟨2, by omega⟩ ⟨0, by omega⟩) = 0 := by
  rw [binaryOutput_semantics]
  simp [layerAt, mulInputCircuit]

example : evalBinaryAddress 1 mulInputCircuit
    (blockRank (outputAddress (s := 3) (d := 1) ⟨2, by omega⟩ ⟨1, by omega⟩) + 1)
    (outputAddress (s := 3) (d := 1) ⟨2, by omega⟩ ⟨1, by omega⟩) = 0 := by
  rw [binaryOutput_semantics]
  simp [layerAt, mulInputCircuit]
  norm_num [Finset.sum_range_succ]

end PitAuditCircuit

#print axioms solution
