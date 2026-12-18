-- Prove2me | solution 1 for StatDiscrimInfo.claim_2p
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:53:06.456283+00:00
-- url     : https://prove2.me/submissions/5f957901-f039-40e0-9aea-6aafaf9f2957

import Mathlib
import Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder
import Definitions.hex_af.hex_2d.Def_StatDiscrimInfo_Decomposition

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

namespace StatDiscrimInfo

/-- Symmetrized cross inequality. -/
theorem aux_cross {Θ : Type*} [Fintype Θ] [LinearOrder Θ] (u v B T : Θ → ℝ)
    (h1 : ∀ x y, x < y → 0 ≤ u x * v y - v x * u y)
    (h2 : ∀ x y, x < y → 0 ≤ B x * T y - B y * T x) :
    (∑ x, v x * B x) * (∑ x, u x * T x) ≤ (∑ x, u x * B x) * (∑ x, v x * T x) := by
  have key : ∀ x y, 0 ≤ (u x * v y - v x * u y) * (B x * T y - B y * T x) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · exact mul_nonneg (h1 x y h) (h2 x y h)
    · subst h; simp
    · have a1 := h1 y x h; have a2 := h2 y x h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hsum : 0 ≤ ∑ x, ∑ y, (u x * v y - v x * u y) * (B x * T y - B y * T x) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => key x y))
  have e1 : ∑ x, ∑ y, (u x * v y - v x * u y) * (B x * T y - B y * T x) =
      ∑ x, ∑ y, (u x * v y - v x * u y) * (B x * T y) +
        ∑ x, ∑ y, (u y * v x - v y * u x) * (B y * T x) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; ring
  have e2 : ∑ x, ∑ y, (u y * v x - v y * u x) * (B y * T x) =
      ∑ x, ∑ y, (u x * v y - v x * u y) * (B x * T y) := Finset.sum_comm
  have e3 : ∑ x, ∑ y, (u x * v y - v x * u y) * (B x * T y) =
      (∑ x, u x * B x) * (∑ x, v x * T x) - (∑ x, v x * B x) * (∑ x, u x * T x) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _; ring
  rw [e1, e2, e3] at hsum
  linarith

variable {Θ : Type*} [Fintype Θ] [LinearOrder Θ] {S S' : Type*} [Fintype S] [Fintype S']

theorem aux_claim_1 [LinearOrder S']
    (q : FullSupportDist Θ) (σ' : SignalStructure Θ S') (hMLR : IsMLR σ')
    (a : Θ → ℝ) (ha : Monotone a) :
    Monotone (fun s' : S' => ∑ θ, posterior q σ' s' θ * a θ) := by
  intro s' t' hst
  rcases hst.lt_or_eq with h | h
  · show ∑ θ, posterior q σ' s' θ * a θ ≤ ∑ θ, posterior q σ' t' θ * a θ
    rw [aux_post_expect, aux_post_expect,
      div_le_div_iff₀ (aux_den_pos q σ' s') (aux_den_pos q σ' t')]
    have := aux_lr_expect (fun θ => q.prob θ * σ'.π s' θ) (fun θ => q.prob θ * σ'.π t' θ) a
      (by
        intro x y hxy
        have h1 := hMLR s' t' x y h hxy
        have h2 : 0 ≤ q.prob x * q.prob y := mul_nonneg (q.pos x).le (q.pos y).le
        have := mul_le_mul_of_nonneg_right h1 h2
        calc q.prob y * σ'.π s' y * (q.prob x * σ'.π t' x)
            = σ'.π s' y * σ'.π t' x * (q.prob x * q.prob y) := by ring
          _ ≤ σ'.π s' x * σ'.π t' y * (q.prob x * q.prob y) := this
          _ = q.prob x * σ'.π s' x * (q.prob y * σ'.π t' y) := by ring) ha
    linarith
  · rw [h]

/-- the "κ is decreasing" step, in cross-multiplied form -/
theorem aux_kappa [LinearOrder S'] (σ' : SignalStructure Θ S') (hMLR : IsMLR σ') (c : S' → ℝ)
    (hc : ∀ t, 0 ≤ c t) (s' : S') (x y : Θ) (hxy : x < y) :
    0 ≤ (∑ t ∈ Finset.univ.filter (fun t => t ≤ s'), σ'.π t x * c t) * (∑ t, σ'.π t y * c t) -
      (∑ t ∈ Finset.univ.filter (fun t => t ≤ s'), σ'.π t y * c t) * (∑ t, σ'.π t x * c t) := by
  set F := Finset.univ.filter (fun t : S' => t ≤ s')
  set G := Finset.univ.filter (fun t : S' => ¬ t ≤ s')
  have hsplit : ∀ z : Θ, ∑ t, σ'.π t z * c t =
      ∑ t ∈ F, σ'.π t z * c t + ∑ t ∈ G, σ'.π t z * c t := fun z =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit x, hsplit y]
  have : (∑ t ∈ F, σ'.π t x * c t) * (∑ t ∈ F, σ'.π t y * c t + ∑ t ∈ G, σ'.π t y * c t) -
      (∑ t ∈ F, σ'.π t y * c t) * (∑ t ∈ F, σ'.π t x * c t + ∑ t ∈ G, σ'.π t x * c t) =
      ∑ j ∈ F, ∑ k ∈ G, (σ'.π j x * σ'.π k y - σ'.π j y * σ'.π k x) * (c j * c k) := by
    rw [mul_add, mul_add, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_mul_sum]
    have hc2 : ∑ i ∈ F, ∑ j ∈ F, σ'.π i x * c i * (σ'.π j y * c j) =
        ∑ i ∈ F, ∑ j ∈ F, σ'.π i y * c i * (σ'.π j x * c j) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hc2]
    have : ∀ (A B C : ℝ), A + B - (A + C) = B - C := fun A B C => by ring
    rw [this, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  rw [this]
  apply Finset.sum_nonneg; intro j hj; apply Finset.sum_nonneg; intro k hk
  simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
  have hjk : j < k := lt_of_le_of_lt hj (not_le.mp hk)
  have := hMLR j k x y hjk hxy
  exact mul_nonneg (by linarith) (mul_nonneg (hc j) (hc k))

theorem aux_muS_eq (r : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (s : S) :
    muS r σ' g s = ∑ θ, r.prob θ * σ.π s θ := by
  unfold muS mu
  apply Finset.sum_congr rfl; intro θ _
  rw [hg.2.2 s θ, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _; ring

theorem aux_muS_pos (r : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (s : S) : 0 < muS r σ' g s := by
  rw [aux_muS_eq r σ σ' g hg]; exact aux_den_pos r σ s

theorem aux_cdf_eq [LinearOrder S'] (r : FullSupportDist Θ) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (s : S) (s' : S') :
    ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond r σ' g s t' =
      (∑ θ, r.prob θ * ∑ t ∈ Finset.univ.filter (fun t => t ≤ s'), σ'.π t θ * g s t) /
        (∑ θ, r.prob θ * ∑ t, σ'.π t θ * g s t) := by
  unfold muCond muSS' muS mu
  rw [← Finset.sum_div]
  congr 1
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro θ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  · apply Finset.sum_congr rfl; intro θ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring

theorem aux_claim_2 [LinearOrder S']
    (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (hMLR : IsMLR σ') (hpq : LRge p q) (s : S) :
    ∀ s' : S', ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond p σ' g s t' ≤
      ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond q σ' g s t' := by
  intro s'
  have hp := aux_muS_pos p σ σ' g hg s
  have hq := aux_muS_pos q σ σ' g hg s
  have ep : muS p σ' g s = ∑ θ, p.prob θ * ∑ t, σ'.π t θ * g s t := by
    unfold muS mu; apply Finset.sum_congr rfl; intro θ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  have eq : muS q σ' g s = ∑ θ, q.prob θ * ∑ t, σ'.π t θ * g s t := by
    unfold muS mu; apply Finset.sum_congr rfl; intro θ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  rw [aux_cdf_eq, aux_cdf_eq, div_le_div_iff₀ (ep ▸ hp) (eq ▸ hq)]
  exact aux_cross q.prob p.prob
    (fun θ => ∑ t ∈ Finset.univ.filter (fun t => t ≤ s'), σ'.π t θ * g s t)
    (fun θ => ∑ t, σ'.π t θ * g s t)
    (fun x y hxy => by have := hpq x y hxy; linarith)
    (fun x y hxy => aux_kappa σ' hMLR (fun t => g s t) (fun t => (hg.1 s t).1) s' x y hxy)

end StatDiscrimInfo

namespace StatDiscrimInfo

end StatDiscrimInfo

open StatDiscrimInfo in
theorem solution {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (hMLR : IsMLR σ') (hpq : LRge q p) (s : S) :
    ∀ s' : S', ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond q σ' g s t' ≤
      ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond p σ' g s t' :=
  aux_claim_2 q p σ σ' g hg hMLR hpq s


