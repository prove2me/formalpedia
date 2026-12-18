-- Prove2me | solution 1 for StatDiscrimInfo.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:51:15.015663+00:00
-- url     : https://prove2.me/submissions/30f93d5a-2f41-4a27-8af5-8ed3ad332fc7

import Mathlib
import Definitions.hex_af.hex_2d.Def_StatDiscrimInfo_Decomposition
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- Symmetrization: the LR-type comparison of (unnormalized) expectations of a monotone function. -/
theorem aux_lr_expect {Θ : Type*} [Fintype Θ] [LinearOrder Θ] (r r' a : Θ → ℝ)
    (hlr : ∀ x y : Θ, x < y → r y * r' x ≤ r x * r' y) (ha : Monotone a) :
    (∑ x, r' x) * (∑ x, r x * a x) ≤ (∑ x, r x) * (∑ x, r' x * a x) := by
  have key : ∀ x y, 0 ≤ (r x * r' y - r y * r' x) * (a y - a x) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · exact mul_nonneg (by linarith [hlr x y h]) (by linarith [ha h.le])
    · subst h; simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlr y x h]) (by linarith [ha h.le])
  have hsum : 0 ≤ ∑ x, ∑ y, (r x * r' y - r y * r' x) * (a y - a x) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => key x y))
  have e1 : ∑ x, ∑ y, (r x * r' y - r y * r' x) * (a y - a x) =
      ∑ x, ∑ y, r x * r' y * (a y - a x) + ∑ x, ∑ y, r y * r' x * (a x - a y) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; ring
  have e2 : ∑ x, ∑ y, r y * r' x * (a x - a y) = ∑ x, ∑ y, r x * r' y * (a y - a x) :=
    Finset.sum_comm
  have e3 : ∑ x, ∑ y, r x * r' y * (a y - a x) =
      (∑ x, r x) * (∑ x, r' x * a x) - (∑ x, r' x) * (∑ x, r x * a x) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun x y => r' x * (r y * a y)),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _; ring
  rw [e1, e2, e3] at hsum
  linarith

/-- Abel summation / first-order stochastic dominance on a finite linear order. -/
theorem aux_fosd_finset {S' : Type*} [LinearOrder S'] (D f : S' → ℝ) (hf : Monotone f)
    (T : Finset S') :
    (∀ y ∈ T, ∑ x ∈ T.filter (fun x => x ≤ y), D x ≤ 0) →
      ∀ c, (∀ x ∈ T, f x ≤ c) → c * ∑ x ∈ T, D x ≤ ∑ x ∈ T, D x * f x := by
  induction T using Finset.induction_on_max with
  | empty => intro _ c _; simp
  | insert a s ha ih =>
    intro hD c hc
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs : ∀ y ∈ s, ∑ x ∈ s.filter (fun x => x ≤ y), D x ≤ 0 := by
      intro y hy
      have := hD y (Finset.mem_insert_of_mem hy)
      rwa [Finset.filter_insert, if_neg (not_le.mpr (ha y hy))] at this
    have hall : ∑ x ∈ s, D x ≤ 0 := by
      rcases s.eq_empty_or_nonempty with h | h
      · simp [h]
      · have := hs (s.max' h) (s.max'_mem h)
        rwa [Finset.filter_true_of_mem (fun x hx => s.le_max' x hx)] at this
    have htot : ∑ x ∈ insert a s, D x ≤ 0 := by
      have := hD a (Finset.mem_insert_self a s)
      rwa [Finset.filter_true_of_mem] at this
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact h.le
      · exact (ha x h).le
    have ih' := ih hs (f a) (fun x hx => hf (ha x hx).le)
    have hfa : f a ≤ c := hc a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    rw [Finset.sum_insert has] at htot
    nlinarith

theorem aux_fosd {S' : Type*} [Fintype S'] [LinearOrder S'] (D f : S' → ℝ) (hf : Monotone f)
    (hD : ∀ y, ∑ x ∈ Finset.univ.filter (fun x => x ≤ y), D x ≤ 0) (h0 : ∑ x, D x = 0) :
    0 ≤ ∑ x, D x * f x := by
  have hb : ∃ c, ∀ x ∈ (Finset.univ : Finset S'), f x ≤ c := by
    rcases (Finset.univ : Finset S').eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨Finset.univ.sup' h f, fun x _ => Finset.le_sup' f (Finset.mem_univ x)⟩
  obtain ⟨c, hc⟩ := hb
  have := aux_fosd_finset D f hf Finset.univ (fun y _ => hD y) c hc
  rw [h0, mul_zero] at this
  exact this

variable {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']

theorem aux_den_pos (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) :
    0 < ∑ θ, q.prob θ * σ.π s θ := by
  obtain ⟨θ0, h0⟩ := σ.pos s
  exact lt_of_lt_of_le (mul_pos (q.pos θ0) h0)
    (Finset.single_le_sum (f := fun θ => q.prob θ * σ.π s θ)
      (fun θ _ => mul_nonneg (q.pos θ).le (σ.nonneg s θ)) (Finset.mem_univ θ0))

theorem aux_post_expect (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) (a : Θ → ℝ) :
    ∑ θ, posterior q σ s θ * a θ = (∑ θ, q.prob θ * σ.π s θ * a θ) / ∑ θ, q.prob θ * σ.π s θ := by
  unfold posterior
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro θ _; ring

theorem aux_post_sum (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S) :
    ∑ θ, posterior q σ s θ = 1 := by
  have := aux_post_expect q σ s (fun _ => 1)
  simp only [mul_one] at this
  rw [this, div_self (aux_den_pos q σ s).ne']

theorem aux_indPay_le (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (s : S)
    (a : Θ → ℝ) (ha : a ∈ A.tasks) : ∑ θ, posterior q σ s θ * a θ ≤ indPay A q σ s :=
  Finset.le_sup' (fun a => ∑ θ, posterior q σ s θ * a θ) ha

theorem aux_indPay_sel (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (â : S → Θ → ℝ) (hâ : IsSelection A q σ â) (s : S) :
    indPay A q σ s = ∑ θ, posterior q σ s θ * â s θ :=
  le_antisymm (Finset.sup'_le _ _ (fun a ha => (hâ s).2 a ha)) (aux_indPay_le A q σ s _ (hâ s).1)

theorem aux_exists_sel (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S) :
    ∃ â, IsSelection A q σ â := by
  have : ∀ s, ∃ a ∈ A.tasks, ∀ b ∈ A.tasks,
      ∑ θ, posterior q σ s θ * b θ ≤ ∑ θ, posterior q σ s θ * a θ :=
    fun s => Finset.exists_max_image A.tasks _ A.nonempty
  choose â h1 h2 using this
  exact ⟨â, fun s => ⟨h1 s, h2 s⟩⟩

/-- average pay as a sum over signals -/
theorem aux_avgPay_signal (A : Firm Θ) (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) :
    avgPay A p q σ = ∑ s, (∑ θ, p.prob θ * σ.π s θ) * indPay A q σ s := by
  unfold avgPay
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro θ _; ring

end StatDiscrimInfo

universe u v w

namespace StatDiscrimInfo

/-- Lemma 1(a) at the level of a single task: a more favorable perception raises the
expected value of any monotone task, signal by signal. -/
theorem aux_expect_mono_LR {Θ : Type*} [Fintype Θ] [LinearOrder Θ] {S : Type*} [Fintype S]
    (q q' : FullSupportDist Θ) (h : LRge q' q) (σ : SignalStructure Θ S) (s : S)
    (a : Θ → ℝ) (ha : Monotone a) :
    ∑ θ, posterior q σ s θ * a θ ≤ ∑ θ, posterior q' σ s θ * a θ := by
  rw [aux_post_expect, aux_post_expect, div_le_div_iff₀ (aux_den_pos q σ s) (aux_den_pos q' σ s)]
  have := aux_lr_expect (fun θ => q.prob θ * σ.π s θ) (fun θ => q'.prob θ * σ.π s θ) a
    (by
      intro x y hxy
      have h1 := h x y hxy
      have h2 : 0 ≤ σ.π s x * σ.π s y := mul_nonneg (σ.nonneg s x) (σ.nonneg s y)
      have := mul_le_mul_of_nonneg_right h1 h2
      calc q.prob y * σ.π s y * (q'.prob x * σ.π s x)
          = q.prob y * q'.prob x * (σ.π s x * σ.π s y) := by ring
        _ ≤ q.prob x * q'.prob y * (σ.π s x * σ.π s y) := this
        _ = q.prob x * σ.π s x * (q'.prob y * σ.π s y) := by ring) ha
  linarith

theorem aux_indPay_mono_LR {Θ : Type*} [Fintype Θ] [LinearOrder Θ] {S : Type*} [Fintype S]
    (A : Firm Θ) (hA : A.IsMonotone) (q q' : FullSupportDist Θ) (h : LRge q' q)
    (σ : SignalStructure Θ S) (s : S) : indPay A q σ s ≤ indPay A q' σ s :=
  Finset.sup'_le _ _ (fun a ha => le_trans (aux_expect_mono_LR q q' h σ s a (hA a ha).monotone)
    (aux_indPay_le A q' σ s a ha))

theorem aux_lemma_1a {Θ : Type*} [Fintype Θ] [LinearOrder Θ] {S : Type*} [Fintype S]
    (p q q' : FullSupportDist Θ) (h : LRge q' q) (σ : SignalStructure Θ S) (A : Firm Θ)
    (hA : A.IsMonotone) : avgPay A p q σ ≤ avgPay A p q' σ := by
  unfold avgPay
  apply Finset.sum_le_sum; intro θ _
  apply mul_le_mul_of_nonneg_left _ (p.pos θ).le
  apply Finset.sum_le_sum; intro s _
  exact mul_le_mul_of_nonneg_left (aux_indPay_mono_LR A hA q q' h σ s) (σ.nonneg s θ)

end StatDiscrimInfo

open StatDiscrimInfo in
theorem solution {Θ : Type u} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    (p q q' : FullSupportDist Θ) :
    (LRge q' q → ∀ (S : Type v) [Fintype S] (σ : SignalStructure Θ S) (A : Firm Θ),
        A.IsMonotone → avgPay A p q σ ≤ avgPay A p q' σ) ∧
    (¬ LRge q' q → ∃ (S : Type) (_ : Fintype S) (σ : SignalStructure Θ S),
        ∀ A : Firm Θ, A.IsMonotone → avgPay A p q' σ < avgPay A p q σ) := by
  classical
  refine ⟨fun h S _ σ A hA => aux_lemma_1a p q q' h σ A hA, fun h => ?_⟩
  unfold LRge at h
  push_neg at h
  obtain ⟨θ1, θ2, h12, hlt⟩ := h
  have hne : θ1 ≠ θ2 := h12.ne
  set e := Fintype.equivFin Θ
  let f : Θ → Fin (Fintype.card Θ) := fun θ => if θ = θ2 then e θ1 else e θ
  have hf : ∀ θ, f θ ≠ e θ2 := by
    intro θ; simp only [f]
    split_ifs with hθ
    · exact fun h => hne (e.injective h)
    · exact fun h => hθ (e.injective h)
  let S := {k : Fin (Fintype.card Θ) // k ≠ e θ2}
  let π : S → Θ → ℝ := fun s θ => if f θ = s.1 then 1 else 0
  have hsum : ∀ θ, ∑ s : S, π s θ = 1 := by
    intro θ
    rw [Finset.sum_eq_single_of_mem (⟨f θ, hf θ⟩ : S) (Finset.mem_univ _)]
    · simp [π]
    · intro b _ hb
      simp only [π]
      rw [if_neg]
      intro h; exact hb (Subtype.ext h.symm)
  have hfθ : ∀ θ, θ ≠ θ2 → f θ = e θ := fun θ h => by simp [f, h]
  let σ : SignalStructure Θ S :=
    { π := π
      nonneg := fun s θ => by simp only [π]; split_ifs <;> norm_num
      sum_one := hsum
      pos := fun s => ⟨e.symm s.1, by
        have hθ : e.symm s.1 ≠ θ2 := fun h => s.2 (by have := congrArg e h; simpa using this)
        simp [π, hfθ _ hθ]⟩ }
  refine ⟨S, inferInstance, σ, fun A hA => ?_⟩
  -- the special signal s0
  let s0 : S := ⟨e θ1, fun h => hne (e.injective h)⟩
  -- pay comparison signal by signal
  have hcmp : ∀ s : S, s ≠ s0 → indPay A q' σ s = indPay A q σ s := by
    intro s hs
    have hk1 : s.1 ≠ e θ1 := fun h => hs (Subtype.ext h)
    set θk := e.symm s.1
    have hθk2 : θk ≠ θ2 := fun h => s.2 (by have := congrArg e h; simpa [θk] using this)
    have hπ : ∀ θ, σ.π s θ = if θ = θk then 1 else 0 := by
      intro θ
      show π s θ = _
      simp only [π, f]
      by_cases h2 : θ = θ2
      · subst h2; simp [hk1.symm, hθk2.symm]
      · simp only [h2, if_false]
        congr 1
        apply propext; constructor
        · intro h; simp [θk, ← h]
        · intro h; simp [h, θk]
    have hpost : ∀ r : FullSupportDist Θ, ∀ θ, posterior r σ s θ = if θ = θk then 1 else 0 := by
      intro r θ
      unfold posterior
      simp_rw [hπ]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs with hθ
      · subst hθ; exact div_self (r.pos _).ne'
      · simp
    unfold indPay
    simp_rw [hpost]
  have hstrict : indPay A q' σ s0 < indPay A q σ s0 := by
    have hπ : ∀ θ, σ.π s0 θ = (if θ = θ1 then 1 else 0) + (if θ = θ2 then 1 else 0) := by
      intro θ
      show π s0 θ = _
      simp only [π, f, s0]
      by_cases h2 : θ = θ2
      · subst h2; simp [hne.symm]
      · simp only [h2, if_false, add_zero]
        congr 1; apply propext; constructor
        · intro h; exact e.injective h
        · intro h; rw [h]
    have hE : ∀ (r : FullSupportDist Θ) (a : Θ → ℝ), ∑ θ, posterior r σ s0 θ * a θ =
        (r.prob θ1 * a θ1 + r.prob θ2 * a θ2) / (r.prob θ1 + r.prob θ2) := by
      intro r a
      rw [aux_post_expect]
      simp_rw [hπ]
      simp only [mul_add, add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' A.nonempty
      (fun a => ∑ θ, posterior q' σ s0 θ * a θ)
    have hmono := hA a ha h12
    unfold indPay at *
    rw [hmax]
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun a => ∑ θ, posterior q σ s0 θ * a θ) ha)
    show ∑ θ, posterior q' σ s0 θ * a θ < ∑ θ, posterior q σ s0 θ * a θ
    rw [hE, hE, div_lt_div_iff₀ (by linarith [q'.pos θ1, q'.pos θ2]) (by linarith [q.pos θ1, q.pos θ2])]
    nlinarith [q.pos θ1, q.pos θ2, q'.pos θ1, q'.pos θ2]
  unfold avgPay
  apply Finset.sum_lt_sum
  · intro θ _
    apply mul_le_mul_of_nonneg_left _ (p.pos θ).le
    apply Finset.sum_le_sum; intro s _
    apply mul_le_mul_of_nonneg_left _ (σ.nonneg s θ)
    by_cases hs : s = s0
    · subst hs; exact hstrict.le
    · exact (hcmp s hs).le
  · refine ⟨θ1, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (p.pos θ1)
    apply Finset.sum_lt_sum
    · intro s _
      apply mul_le_mul_of_nonneg_left _ (σ.nonneg s θ1)
      by_cases hs : s = s0
      · subst hs; exact hstrict.le
      · exact (hcmp s hs).le
    · refine ⟨s0, Finset.mem_univ _, ?_⟩
      apply mul_lt_mul_of_pos_left hstrict
      show 0 < π s0 θ1
      simp [π, f, s0, hne]


