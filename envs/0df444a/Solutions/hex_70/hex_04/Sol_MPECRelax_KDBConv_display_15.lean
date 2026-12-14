-- Prove2me | solution 1 for MPECRelax.KDBConv.display_15
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:48:41.075416+00:00
-- url     : https://prove2.me/submissions/cbce9b42-0f70-403a-bb95-07b27b567953

import Mathlib
import Definitions.hex_6a.hex_b0.Def_MPECRelax_KDBConv_Basic

open Filter Topology

open MPECRelax.KDBConv

namespace P2M_7004322d

/-- Caratheodory-type reduction: any linear combination can be rewritten with a sign-compatible
coefficient vector (each new coefficient is zero or has the sign of the old one) whose support
indexes a linearly independent subfamily. -/
theorem carath {Ω V : Type*} [Fintype Ω] [AddCommGroup V] [Module ℝ V]
    (v : Ω → V) (w : Ω → ℝ) :
    ∃ w' : Ω → ℝ, ∑ ω, w' ω • v ω = ∑ ω, w ω • v ω ∧ (∀ ω, w' ω = 0 ∨ 0 < w' ω * w ω) ∧
      LinearIndepOn ℝ v (Function.support w') := by
  classical
  induction hN : (Finset.univ.filter (fun ω => w ω ≠ 0)).card using Nat.strong_induction_on
    generalizing w with
  | _ N ih =>
  have hsupp : Function.support w = ↑(Finset.univ.filter (fun ω => w ω ≠ 0)) := by
    ext ω; simp
  by_cases hli : LinearIndepOn ℝ v (Function.support w)
  · refine ⟨w, rfl, fun ω => ?_, hli⟩
    by_cases h : w ω = 0
    · exact Or.inl h
    · exact Or.inr (mul_self_pos.mpr h)
  · rw [hsupp, linearIndepOn_finset_iff] at hli
    push Not at hli
    obtain ⟨f, hf0, i0, hi0S, hi0⟩ := hli
    set c : Ω → ℝ := fun ω => if w ω ≠ 0 then f ω else 0 with hc
    have hcw : ∀ ω, c ω ≠ 0 → w ω ≠ 0 := by
      intro ω h h'
      apply h
      simp [hc, h']
    have hcsum' : ∑ ω, c ω • v ω =
        ∑ i ∈ Finset.univ.filter (fun ω => w ω ≠ 0), f i • v i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      simp only [hc]
      split_ifs <;> simp
    have hcsum : ∑ ω, c ω • v ω = 0 := by rw [hcsum', hf0]
    have hTne : (Finset.univ.filter (fun ω => c ω ≠ 0)).Nonempty := by
      refine ⟨i0, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0S ⊢
      simp [hc, hi0S, hi0]
    obtain ⟨k, hkT, hkmin⟩ := Finset.exists_min_image _ (fun ω => |w ω / c ω|) hTne
    have hck : c k ≠ 0 := by simpa using hkT
    set t := w k / c k with ht
    set w2 : Ω → ℝ := fun ω => w ω - t * c ω with hw2
    have hw2k : w2 k = 0 := by
      simp only [hw2, ht]
      field_simp
      ring
    have hcompat : ∀ ω, w2 ω = 0 ∨ 0 < w2 ω * w ω := by
      intro ω
      by_cases hcω : c ω = 0
      · simp only [hw2, hcω, mul_zero, sub_zero]
        by_cases h : w ω = 0
        · exact Or.inl h
        · exact Or.inr (mul_self_pos.mpr h)
      · have hwω := hcw ω hcω
        have hle : |t| ≤ |w ω / c ω| := hkmin ω (by simpa using hcω)
        have key : t * c ω * w ω ≤ w ω * w ω := by
          have h1 : |t| * |c ω| ≤ |w ω| := by
            rw [abs_div (w ω) (c ω), le_div_iff₀ (abs_pos.mpr hcω)] at hle
            exact hle
          calc t * c ω * w ω ≤ |t * c ω * w ω| := le_abs_self _
            _ = |t| * |c ω| * |w ω| := by rw [abs_mul, abs_mul]
            _ ≤ |w ω| * |w ω| := by gcongr
            _ = w ω * w ω := abs_mul_abs_self _
        by_cases h2 : w2 ω = 0
        · exact Or.inl h2
        · right
          have hnn : 0 ≤ w2 ω * w ω := by simp only [hw2]; nlinarith
          rcases hnn.lt_or_eq with h | h
          · exact h
          · exfalso
            rcases mul_eq_zero.mp h.symm with h' | h'
            · exact h2 h'
            · exact hwω h'
    have hsum2 : ∑ ω, w2 ω • v ω = ∑ ω, w ω • v ω := by
      simp only [hw2, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hcsum,
        smul_zero, sub_zero]
    have hcard : (Finset.univ.filter (fun ω => w2 ω ≠ 0)).card < N := by
      rw [← hN]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcw k hck
        · simp [hw2k]
      · intro ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h hw
        rcases hcompat ω with h' | h'
        · exact h h'
        · rw [hw, mul_zero] at h'; exact lt_irrefl 0 h'
    obtain ⟨w', hw'sum, hw'compat, hw'li⟩ := ih _ hcard w2 rfl
    refine ⟨w', hw'sum.trans hsum2, fun ω => ?_, hw'li⟩
    rcases hw'compat ω with h | h
    · exact Or.inl h
    · right
      rcases hcompat ω with h' | h'
      · rw [h', mul_zero] at h; exact absurd h (lt_irrefl 0)
      · nlinarith [mul_pos h h', sq_nonneg (w2 ω)]

end P2M_7004322d

open P2M_7004322d in
theorem solution {n m p l : ℕ} (P : MPEC n m p l) (x : MPECRelax.ScholtesConv.E n)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) (α β ηG ηH : Fin l → ℝ)
    (h11 : gradient P.f x + ∑ i, lam i • gradient (P.g i) x + ∑ j, mu j • gradient (P.h j) x
        - ∑ i, α i • gradient (P.G i) x - ∑ i, β i • gradient (P.H i) x
        - ∑ i, ηG i • gradient (P.G i) x - ∑ i, ηH i • gradient (P.H i) x = 0)
    (hlam : ∀ i, 0 ≤ lam i) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (h13 : Function.support α ∩ Function.support ηG = ∅ ∧
      Function.support β ∩ Function.support ηH = ∅ ∧
      Function.support ηG ∩ Function.support ηH = ∅)
    (h14 : (∀ i ∈ Function.support ηG ∩ Function.support β, 0 < ηG i) ∧
      (∀ i ∈ Function.support ηH ∩ Function.support α, 0 < ηH i)) :
    ∃ (lam' : Fin m → ℝ) (mu' : Fin p → ℝ) (α' β' ηG' ηH' : Fin l → ℝ),
      (gradient P.f x + ∑ i, lam' i • gradient (P.g i) x + ∑ j, mu' j • gradient (P.h j) x
        - ∑ i, α' i • gradient (P.G i) x - ∑ i, β' i • gradient (P.H i) x
        - ∑ i, ηG' i • gradient (P.G i) x - ∑ i, ηH' i • gradient (P.H i) x = 0) ∧
      (∀ i, 0 ≤ lam' i) ∧ (∀ i, 0 ≤ α' i) ∧ (∀ i, 0 ≤ β' i) ∧
      Function.support lam' ⊆ Function.support lam ∧
      Function.support mu' ⊆ Function.support mu ∧
      Function.support α' ⊆ Function.support α ∧ Function.support β' ⊆ Function.support β ∧
      Function.support ηG' ⊆ Function.support ηG ∧ Function.support ηH' ⊆ Function.support ηH ∧
      (∀ i ∈ Function.support ηG' ∩ Function.support β', 0 < ηG' i) ∧
      (∀ i ∈ Function.support ηH' ∩ Function.support α', 0 < ηH' i) ∧
      LinearIndependent ℝ
        (Sum.elim (fun i : ↥(Function.support lam') => gradient (P.g i.1) x)
          (Sum.elim (fun j : ↥(Function.support mu') => gradient (P.h j.1) x)
            (Sum.elim
              (fun i : ↥(Function.support α' ∪ Function.support ηG') => gradient (P.G i.1) x)
              (fun i : ↥(Function.support β' ∪ Function.support ηH') =>
                gradient (P.H i.1) x)))) := by
  classical
  have dαG : ∀ i, α i ≠ 0 → ηG i = 0 := by
    intro i h1
    by_contra h2
    have : i ∈ Function.support α ∩ Function.support ηG := ⟨h1, h2⟩
    rw [h13.1] at this
    exact this
  have dβH : ∀ i, β i ≠ 0 → ηH i = 0 := by
    intro i h1
    by_contra h2
    have : i ∈ Function.support β ∩ Function.support ηH := ⟨h1, h2⟩
    rw [h13.2.1] at this
    exact this
  set v : Fin m ⊕ Fin p ⊕ Fin l ⊕ Fin l → MPECRelax.ScholtesConv.E n :=
    Sum.elim (fun i => gradient (P.g i) x) (Sum.elim (fun j => gradient (P.h j) x)
      (Sum.elim (fun i => gradient (P.G i) x) (fun i => gradient (P.H i) x))) with hv
  set w : Fin m ⊕ Fin p ⊕ Fin l ⊕ Fin l → ℝ :=
    Sum.elim lam (Sum.elim mu (Sum.elim (fun i => -(α i + ηG i)) (fun i => -(β i + ηH i))))
    with hw
  obtain ⟨w', hsum, hcompat, hli⟩ := carath v w
  have cl : ∀ i, w' (Sum.inl i) = 0 ∨ 0 < w' (Sum.inl i) * lam i := fun i => hcompat (Sum.inl i)
  have cm : ∀ j, w' (Sum.inr (Sum.inl j)) = 0 ∨ 0 < w' (Sum.inr (Sum.inl j)) * mu j :=
    fun j => hcompat (Sum.inr (Sum.inl j))
  have cG : ∀ i, w' (Sum.inr (Sum.inr (Sum.inl i))) = 0 ∨
      0 < w' (Sum.inr (Sum.inr (Sum.inl i))) * (-(α i + ηG i)) :=
    fun i => hcompat (Sum.inr (Sum.inr (Sum.inl i)))
  have cH : ∀ i, w' (Sum.inr (Sum.inr (Sum.inr i))) = 0 ∨
      0 < w' (Sum.inr (Sum.inr (Sum.inr i))) * (-(β i + ηH i)) :=
    fun i => hcompat (Sum.inr (Sum.inr (Sum.inr i)))
  obtain ⟨lam', hlam'⟩ : ∃ f : Fin m → ℝ, ∀ i, f i = w' (Sum.inl i) := ⟨_, fun _ => rfl⟩
  obtain ⟨mu', hmu'⟩ : ∃ f : Fin p → ℝ, ∀ j, f j = w' (Sum.inr (Sum.inl j)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a', ha'⟩ : ∃ f : Fin l → ℝ, ∀ i, f i = -w' (Sum.inr (Sum.inr (Sum.inl i))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ f : Fin l → ℝ, ∀ i, f i = -w' (Sum.inr (Sum.inr (Sum.inr i))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨α', hα'⟩ : ∃ f : Fin l → ℝ, ∀ i, f i = if α i ≠ 0 then a' i else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ f : Fin l → ℝ, ∀ i, f i = if β i ≠ 0 then b' i else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ηG', hηG'⟩ : ∃ f : Fin l → ℝ, ∀ i, f i = if ηG i ≠ 0 then a' i else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ηH', hηH'⟩ : ∃ f : Fin l → ℝ, ∀ i, f i = if ηH i ≠ 0 then b' i else 0 :=
    ⟨_, fun _ => rfl⟩
  have hsplitG : ∀ i, α' i + ηG' i = a' i := by
    intro i
    rw [hα' i, hηG' i]
    by_cases h1 : α i = 0 <;> by_cases h2 : ηG i = 0
    · simp only [h1, h2, ne_eq, not_true_eq_false, if_false, add_zero]
      rcases cG i with h | h
      · rw [ha' i, h, neg_zero]
      · rw [h1, h2] at h; simp at h
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (dαG i h1) h2
  have hsplitH : ∀ i, β' i + ηH' i = b' i := by
    intro i
    rw [hβ' i, hηH' i]
    by_cases h1 : β i = 0 <;> by_cases h2 : ηH i = 0
    · simp only [h1, h2, ne_eq, not_true_eq_false, if_false, add_zero]
      rcases cH i with h | h
      · rw [hb' i, h, neg_zero]
      · rw [h1, h2] at h; simp at h
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (dβH i h1) h2
  refine ⟨lam', mu', α', β', ηG', ηH', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the stationarity equation
    have hsum' := hsum
    simp only [hv, hw, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hsum'
    have e1 : ∑ i, lam' i • gradient (P.g i) x = ∑ i, w' (Sum.inl i) • gradient (P.g i) x := by
      simp [hlam']
    have e2 : ∑ j, mu' j • gradient (P.h j) x =
        ∑ j, w' (Sum.inr (Sum.inl j)) • gradient (P.h j) x := by
      simp [hmu']
    have eG : ∑ i, α' i • gradient (P.G i) x + ∑ i, ηG' i • gradient (P.G i) x =
        -∑ i, w' (Sum.inr (Sum.inr (Sum.inl i))) • gradient (P.G i) x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_smul, hsplitG i, ha' i, neg_smul]
    have eH : ∑ i, β' i • gradient (P.H i) x + ∑ i, ηH' i • gradient (P.H i) x =
        -∑ i, w' (Sum.inr (Sum.inr (Sum.inr i))) • gradient (P.H i) x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_smul, hsplitH i, hb' i, neg_smul]
    have eG0 : ∑ i, (-(α i + ηG i)) • gradient (P.G i) x =
        -(∑ i, α i • gradient (P.G i) x) - ∑ i, ηG i • gradient (P.G i) x := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [neg_smul, add_smul]
      abel
    have eH0 : ∑ i, (-(β i + ηH i)) • gradient (P.H i) x =
        -(∑ i, β i • gradient (P.H i) x) - ∑ i, ηH i • gradient (P.H i) x := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [neg_smul, add_smul]
      abel
    rw [e1, e2]
    linear_combination (norm := module) h11 + hsum' - eG - eH + eG0 + eH0
  · intro i
    rw [hlam' i]
    rcases cl i with h | h
    · rw [h]
    · by_contra hneg
      push Not at hneg
      nlinarith [hlam i]
  · intro i
    rw [hα' i]
    split_ifs with h1
    · rw [ha' i]
      have hpos : 0 < α i := lt_of_le_of_ne (hα i) (Ne.symm h1)
      have hG0 := dαG i h1
      rcases cG i with h | h
      · rw [h, neg_zero]
      · rw [hG0, add_zero] at h
        nlinarith
    · exact le_refl 0
  · intro i
    rw [hβ' i]
    split_ifs with h1
    · rw [hb' i]
      have hpos : 0 < β i := lt_of_le_of_ne (hβ i) (Ne.symm h1)
      have hH0 := dβH i h1
      rcases cH i with h | h
      · rw [h, neg_zero]
      · rw [hH0, add_zero] at h
        nlinarith
    · exact le_refl 0
  · intro i hi
    rw [Function.mem_support] at hi ⊢
    rw [hlam' i] at hi
    rcases cl i with h | h
    · exact absurd h hi
    · intro h0
      rw [h0, mul_zero] at h
      exact lt_irrefl 0 h
  · intro j hj
    rw [Function.mem_support] at hj ⊢
    rw [hmu' j] at hj
    rcases cm j with h | h
    · exact absurd h hj
    · intro h0
      rw [h0, mul_zero] at h
      exact lt_irrefl 0 h
  · intro i hi
    rw [Function.mem_support] at hi ⊢
    intro h0
    apply hi
    rw [hα' i]
    simp [h0]
  · intro i hi
    rw [Function.mem_support] at hi ⊢
    intro h0
    apply hi
    rw [hβ' i]
    simp [h0]
  · intro i hi
    rw [Function.mem_support] at hi ⊢
    intro h0
    apply hi
    rw [hηG' i]
    simp [h0]
  · intro i hi
    rw [Function.mem_support] at hi ⊢
    intro h0
    apply hi
    rw [hηH' i]
    simp [h0]
  · rintro i ⟨h1, h2⟩
    rw [Function.mem_support] at h1 h2
    have hG : ηG i ≠ 0 := by
      intro h0; apply h1; rw [hηG' i]; simp [h0]
    have hB : β i ≠ 0 := by
      intro h0; apply h2; rw [hβ' i]; simp [h0]
    have hpos : 0 < ηG i := h14.1 i ⟨hG, hB⟩
    have hA0 : α i = 0 := by
      by_contra hA
      exact hG (dαG i hA)
    rw [hηG' i, if_pos hG, ha' i] at h1 ⊢
    rcases cG i with h | h
    · rw [h, neg_zero] at h1
      exact absurd rfl h1
    · rw [hA0, zero_add] at h
      nlinarith
  · rintro i ⟨h1, h2⟩
    rw [Function.mem_support] at h1 h2
    have hH : ηH i ≠ 0 := by
      intro h0; apply h1; rw [hηH' i]; simp [h0]
    have hA : α i ≠ 0 := by
      intro h0; apply h2; rw [hα' i]; simp [h0]
    have hpos : 0 < ηH i := h14.2 i ⟨hH, hA⟩
    have hB0 : β i = 0 := by
      by_contra hB
      exact hH (dβH i hB)
    rw [hηH' i, if_pos hH, hb' i] at h1 ⊢
    rcases cH i with h | h
    · rw [h, neg_zero] at h1
      exact absurd rfl h1
    · rw [hB0, zero_add] at h
      nlinarith
  · -- linear independence
    have hmemL : ∀ i, i ∈ Function.support lam' → Sum.inl i ∈ Function.support w' := by
      intro i hi
      rw [Function.mem_support] at hi ⊢
      rwa [hlam' i] at hi
    have hmemM : ∀ j, j ∈ Function.support mu' →
        Sum.inr (Sum.inl j) ∈ Function.support w' := by
      intro j hj
      rw [Function.mem_support] at hj ⊢
      rwa [hmu' j] at hj
    have hmemG : ∀ i, i ∈ Function.support α' ∪ Function.support ηG' →
        Sum.inr (Sum.inr (Sum.inl i)) ∈ Function.support w' := by
      intro i hi
      rw [Function.mem_support]
      intro h0
      have ha0 : a' i = 0 := by rw [ha' i, h0, neg_zero]
      rcases hi with hi | hi <;> rw [Function.mem_support] at hi <;> apply hi
      · rw [hα' i]; split_ifs <;> simp [ha0]
      · rw [hηG' i]; split_ifs <;> simp [ha0]
    have hmemH : ∀ i, i ∈ Function.support β' ∪ Function.support ηH' →
        Sum.inr (Sum.inr (Sum.inr i)) ∈ Function.support w' := by
      intro i hi
      rw [Function.mem_support]
      intro h0
      have hb0 : b' i = 0 := by rw [hb' i, h0, neg_zero]
      rcases hi with hi | hi <;> rw [Function.mem_support] at hi <;> apply hi
      · rw [hβ' i]; split_ifs <;> simp [hb0]
      · rw [hηH' i]; split_ifs <;> simp [hb0]
    let φ : ↥(Function.support lam') ⊕ ↥(Function.support mu') ⊕
        ↥(Function.support α' ∪ Function.support ηG') ⊕
        ↥(Function.support β' ∪ Function.support ηH') → ↥(Function.support w') :=
      Sum.elim (fun i => ⟨Sum.inl i.1, hmemL i.1 i.2⟩)
        (Sum.elim (fun j => ⟨Sum.inr (Sum.inl j.1), hmemM j.1 j.2⟩)
          (Sum.elim (fun i => ⟨Sum.inr (Sum.inr (Sum.inl i.1)), hmemG i.1 i.2⟩)
            (fun i => ⟨Sum.inr (Sum.inr (Sum.inr i.1)), hmemH i.1 i.2⟩)))
    have hφ : Function.Injective φ := by
      rintro (⟨i, hi⟩ | ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, hi⟩) (⟨i', hi'⟩ | ⟨j', hj'⟩ | ⟨i', hi'⟩ | ⟨i', hi'⟩)
        h <;> simp [φ] at h <;> subst h <;> rfl
    have key := LinearIndependent.comp hli φ hφ
    convert key using 1
    funext z
    rcases z with i | j | i | i <;> rfl
