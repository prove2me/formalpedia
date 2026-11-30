-- Prove2me | solution 1 for PhaseEncodedQGE.layer_occupancy
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T01:30:47.160447+00:00
-- url     : https://prove2.me/submissions/35268d0f-e8a0-4c1b-9a61-6a7fe6f5e030

import Definitions.hex_e5.hex_c7.Def_PhaseEncodedQGE_SortedReadout

set_option autoImplicit false

set_option autoImplicit false

namespace PhaseEncodedQGE
namespace TemplateProof

open Matrix


@[simp] theorem rot_zero (P : Axis) : rot P 0 = 1 := by
  simp [rot]

@[simp] theorem mixer_zero (n : ℕ) (P : Axis) : mixer (n := n) P 0 = 1 := by
  classical
  ext x y
  simp only [mixer, Matrix.of_apply, rot_zero, Matrix.one_apply]
  by_cases hxy : x = y
  · subst y; simp
  · have hex : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    obtain ⟨i, hi⟩ := hex
    rw [if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

@[simp] theorem circuitState_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    circuitState prep P r G γ 0 x = preMixer prep r G γ x := by
  simp [circuitState, edgeMat, preMixer, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, Pi.mul_apply]


@[simp] theorem edgePhase_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (edgePhase G γ x) = 1 := by
  classical
  unfold edgePhase
  rw [map_prod]
  apply Finset.prod_eq_one
  intro e he
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.div_re]

@[simp] theorem preMixer_normSq {n : ℕ} (prep : Outcome n → ℂ) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (preMixer prep r G γ x) = Complex.normSq (prep x) := by
  simp [preMixer, map_mul, map_pow]

@[simp] theorem born_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    born prep P r G γ 0 x = Complex.normSq (prep x) := by
  simp [born]

@[simp] theorem rot_X_normSq (η : ℝ) (b : Bool) :
    Complex.normSq (rot .X η b false) =
      if b = false then Real.cos (η / 2) ^ 2 else Real.sin (η / 2) ^ 2 := by
  cases b
  · have hr : rot Axis.X η false false = (Real.cos (η / 2) : ℂ) := by
      simp [rot, pauli, QAlgorithms.pauliX]
    rw [hr, Complex.normSq_ofReal]
    simp [pow_two]
  · have hr : rot Axis.X η true false = -Complex.I * (Real.sin (η / 2) : ℂ) := by
      simp [rot, pauli, QAlgorithms.pauliX]
    rw [hr, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    simp [pow_two]

theorem cubic_maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (v : Fin n) :
    maxDegree G = 3 := by
  unfold maxDegree
  rw [show degree G = fun _ => 3 from funext hG]
  exact Finset.sup_const ⟨v, Finset.mem_univ v⟩ 3

theorem degPrep_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (x : Outcome n) :
    Complex.normSq (degPrep G η x) =
      Real.cos (η / 2) ^ (2 * (defects x).card) *
        Real.sin (η / 2) ^ (2 * (n - (defects x).card)) := by
  classical
  unfold degPrep
  rw [map_prod]
  have hh : ∀ v : Fin n,
      Complex.normSq (rot Axis.X (η * ↑(degree G v) / ↑(maxDegree G)) (x v) false) =
        if x v = false then Real.cos (η / 2) ^ 2 else Real.sin (η / 2) ^ 2 := by
    intro v
    rw [hG v, cubic_maxDegree G hG v]
    norm_num
  simp_rw [hh]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter (fun v : Fin n => ¬x v = false)).card = n - (defects x).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v : Fin n => x v = false)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold defects
    omega
  simp only [Finset.prod_const, hc, ← pow_mul]
  rfl

 theorem born_zero_deg {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (P : Axis) (r : ℕ) (x : Outcome n) :
    born (degPrep G η) P r G γ 0 x =
      Real.cos (η / 2) ^ (2 * (defects x).card) *
        Real.sin (η / 2) ^ (2 * (n - (defects x).card)) := by
  rw [born_zero, degPrep_normSq G hG]


end TemplateProof
end PhaseEncodedQGE


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PhaseEncodedQGE
namespace LayerProof

@[fun_prop] lemma continuous_mixer {n : ℕ} (P : Axis) :
    Continuous (fun β : ℝ => (mixer (n := n) P β)) := by
  unfold mixer rot
  fun_prop

@[fun_prop] lemma continuous_state {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) :
    Continuous (fun β : ℝ => circuitState prep P r G γ β) := by
  unfold circuitState
  fun_prop

lemma continuous_born {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Continuous (fun β : ℝ => born prep P r G γ β x) := by
  unfold born
  fun_prop


end LayerProof
end PhaseEncodedQGE

namespace PhaseEncodedQGE.LayerProof

lemma sort_add_separated (s t : Multiset ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ t, b ≤ a) :
    (s + t).sort (· ≥ ·) = s.sort (· ≥ ·) ++ t.sort (· ≥ ·) := by
  have hp : List.Perm ((s + t).sort (· ≥ ·)) (s.sort (· ≥ ·) ++ t.sort (· ≥ ·)) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add]
    simp
  letI : Std.Antisymm (fun a b : ℝ => b ≤ a) := ⟨fun a b hab hba => le_antisymm hba hab⟩
  apply List.Perm.eq_of_pairwise' (r := fun a b : ℝ => b ≤ a) _ _ hp
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_append]
    exact ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, by simpa using h⟩

noncomputable def outcomeDefectsEquiv (n : ℕ) : Outcome n ≃ Finset (Fin n) where
  toFun := defects
  invFun := fun s i => if i ∈ s then false else true
  left_inv x := by
    ext i
    cases hx : x i <;> simp [defects, hx]
  right_inv s := by
    ext i
    simp [defects]

lemma count_defect_layer (n m : ℕ) :
    ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).card =
      n.choose m := by
  classical
  have hc : ((Finset.univ : Finset (Fin n)).powersetCard m).card = n.choose m := by simp
  rw [← hc]
  apply Finset.card_bij (fun x _ => defects x)
  · intro x hx
    simpa using (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    exact (outcomeDefectsEquiv n).injective hxy
  · intro s hs
    refine ⟨(outcomeDefectsEquiv n).symm s, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change ((outcomeDefectsEquiv n) ((outcomeDefectsEquiv n).symm s)).card = m
      simpa using (Finset.mem_powersetCard.mp hs).2
    · exact (outcomeDefectsEquiv n).apply_symm_apply s

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE.LayerProof

lemma count_defect_before (n m : ℕ) :
    ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card < m)).card =
      ∑ i ∈ Finset.range m, n.choose i := by
  classical
  have hf := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Outcome n)) (Finset.range m) (fun x => (defects x).card)
  simpa [count_defect_layer] using hf.symm

lemma multiset_partition_by_label {α : Type*} (s : Multiset α) (label : α → ℕ) (m : ℕ) :
    s = s.filter (fun x => label x < m) + s.filter (fun x => label x = m) +
      s.filter (fun x => m < label x) := by
  classical
  ext x
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy (label x) m with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

lemma sorted_fiber_block {α : Type*} (s : Multiset α) (label : α → ℕ) (f : α → ℝ) (m : ℕ)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, label a < label b → f b < f a) :
    (((s.map f).sort (· ≥ ·)).drop (s.filter (fun a => label a < m)).card).take
        (s.filter (fun a => label a = m)).card =
      ((s.filter (fun a => label a = m)).map f).sort (· ≥ ·) := by
  classical
  let lo := s.filter (fun a => label a < m)
  let mid := s.filter (fun a => label a = m)
  let hi := s.filter (fun a => m < label a)
  have h₁ : ∀ a ∈ lo.map f, ∀ b ∈ mid.map f, b ≤ a := by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.mp hb
    have ha'' := Multiset.mem_filter.mp ha'
    have hb'' := Multiset.mem_filter.mp hb'
    exact (hsep a' ha''.1 b' hb''.1 (by omega)).le
  have h₂ : ∀ a ∈ (lo.map f + mid.map f), ∀ b ∈ hi.map f, b ≤ a := by
    intro a ha b hb
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.mp hb
    have hb'' := Multiset.mem_filter.mp hb'
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
      have ha'' := Multiset.mem_filter.mp ha'
      exact (hsep a' ha''.1 b' hb''.1 (by omega)).le
    · obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
      have ha'' := Multiset.mem_filter.mp ha'
      exact (hsep a' ha''.1 b' hb''.1 (by omega)).le
  have hs : s.map f = lo.map f + mid.map f + hi.map f := by
    rw [multiset_partition_by_label s label m]
    simp only [Multiset.map_add]
    rfl
  rw [hs, sort_add_separated _ _ h₂, sort_add_separated _ _ h₁]
  simp [List.append_assoc, lo, mid, hi]

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE.LayerProof

lemma weight_strict_decreasing (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (n i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
    a ^ j * b ^ (n - j) < a ^ i * b ^ (n - i) := by
  have hb : 0 < b := ha.trans hab
  have hk : j - i ≠ 0 := by omega
  have hp : a ^ (j - i) < b ^ (j - i) := pow_lt_pow_left₀ hab ha.le hk
  have hj : j = i + (j - i) := by omega
  have hn : n - i = (n - j) + (j - i) := by omega
  calc
    a ^ j * b ^ (n - j) = (a ^ i * b ^ (n - j)) * a ^ (j - i) := by
      nth_rw 1 [hj]
      rw [pow_add]
      ring
    _ < (a ^ i * b ^ (n - j)) * b ^ (j - i) :=
      mul_lt_mul_of_pos_left hp (mul_pos (pow_pos ha _) (pow_pos hb _))
    _ = a ^ i * b ^ (n - i) := by rw [hn, pow_add]; ring

lemma degree_weights_strict (η : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (n i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
    Real.cos (η / 2) ^ (2 * j) * Real.sin (η / 2) ^ (2 * (n - j)) <
      Real.cos (η / 2) ^ (2 * i) * Real.sin (η / 2) ^ (2 * (n - i)) := by
  have hc : 0 < Real.cos (η / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin (η / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.tan_eq_sin_div_cos] at ht
  have hcs : Real.cos (η / 2) < Real.sin (η / 2) := by
    have hh := (lt_div_iff₀ hc).mp ht
    simpa using hh
  have hsq : Real.cos (η / 2) ^ 2 < Real.sin (η / 2) ^ 2 := by nlinarith
  simpa only [pow_mul] using weight_strict_decreasing
    (Real.cos (η / 2) ^ 2) (Real.sin (η / 2) ^ 2) (sq_pos_of_pos hc) hsq n i j hij hjn

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE.LayerProof
open Filter Topology

lemma layer_occupancy (n : ℕ) (η γ : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (P : Axis) (r : ℕ) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G : SimpleGraph (Fin n), IsCubic G → ∀ m : ℕ,
      block (degPrep G η) P r G γ β m =
        (((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep G η) P r G γ β)).sort (· ≥ ·) := by
  classical
  have hevent : ∀ᶠ β in 𝓝 (0 : ℝ),
      ∀ G : {G : SimpleGraph (Fin n) // IsCubic G}, ∀ x y : Outcome n,
        (defects x).card < (defects y).card →
          born (degPrep G.val η) P r G.val γ β y < born (degPrep G.val η) P r G.val γ β x := by
    apply Filter.eventually_all.mpr
    intro G
    apply Filter.eventually_all.mpr
    intro x
    apply Filter.eventually_all.mpr
    intro y
    by_cases hxy : (defects x).card < (defects y).card
    · have hz : born (degPrep G.val η) P r G.val γ 0 y <
          born (degPrep G.val η) P r G.val γ 0 x := by
        rw [TemplateProof.born_zero_deg G.val G.property η γ P r y,
          TemplateProof.born_zero_deg G.val G.property η γ P r x]
        exact degree_weights_strict η hη0 hηπ ht n _ _ hxy
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp))
      have hv : ∀ᶠ β in 𝓝 (0 : ℝ),
          born (degPrep G.val η) P r G.val γ β y < born (degPrep G.val η) P r G.val γ β x :=
        (isOpen_lt (continuous_born _ P r G.val γ y)
          (continuous_born _ P r G.val γ x)).mem_nhds hz
      filter_upwards [hv] with β hβ
      exact fun _ => hβ
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hxy h))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨ε, hε, ?_⟩
  intro β hβ G hG m
  have hβball : β ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Real.dist_eq, abs_of_pos hβ.1] using hβ.2
  have hs := he hβball
  have hsort := sorted_fiber_block (Finset.univ : Finset (Outcome n)).val
    (fun x => (defects x).card) (born (degPrep G η) P r G γ β) m
    (fun a _ b _ hab => hs ⟨G, hG⟩ a b hab)
  have hc0 : (((Finset.univ : Finset (Outcome n)).val).filter
      (fun x => (defects x).card < m)).card = ∑ i ∈ Finset.range m, n.choose i :=
    count_defect_before n m
  have hcm : (((Finset.univ : Finset (Outcome n)).val).filter
      (fun x => (defects x).card = m)).card = n.choose m := count_defect_layer n m
  rw [hc0, hcm] at hsort
  simpa only [block, sortedReadout, Finset.filter_val] using hsort

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE

open Matrix

/-- Layer occupancy (Miller, Lee, *Structural Accessibility in Phase-Encoded Quantum Graph Embeddings*, STOC 2027 submission (build 2026-11-03), §2, p.5, "Defect layers and blocks").

Fix the degree-aware preparation on cubic graphs with `0 < η < π` and `t = tan(η/2) > 1`. For `β`
small enough the `m`-defect layer occupies the `m`-defect block: the entries of the sorted readout
at the ranks `K_{m−1}(n) + 1, …, K_m(n)` are exactly the Born probabilities `p_G(x; β)` of the
outcomes with `m` defects, in descending order.

**Formalization Note** The threshold `β₀` is chosen before the graph and the layer, which for fixed
`n` is equivalent to choosing it per graph (there are finitely many graphs on `Fin n` and finitely
many nonempty layers). The statement is made for every mixer axis and every `r`. -/
theorem _root_.solution (n : ℕ) (η γ : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (P : Axis) (r : ℕ) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G : SimpleGraph (Fin n), IsCubic G → ∀ m : ℕ,
      block (degPrep G η) P r G γ β m =
        (((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep G η) P r G γ β)).sort (· ≥ ·) := by
  exact LayerProof.layer_occupancy n η γ hη0 hηπ ht P r

end PhaseEncodedQGE
