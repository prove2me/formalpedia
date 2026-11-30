-- Prove2me | solution 1 for SelfDualLP.Regularity.Supplement.theorem_2_iii
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:40:10.15224+00:00
-- url     : https://prove2.me/submissions/58c780f3-62f9-4885-a1b6-ddf396af6de0

import Definitions.hex_77.hex_36.Def_SelfDualLP_Regularity_HLP

open Matrix

open SelfDualLP
open SelfDualLP.Regularity

open SelfDualLP.Regularity

/-- **Theorem 2 (iii), corrected** (Ye–Todd–Mizuno 1994, p. 57). For arbitrary data `A, b, c`
and initial points `x⁰ > 0`, `s⁰ > 0`, `y⁰`, (HLP) has an optimal solution; on its optimal
solution set the coordinates `x, τ, θ, s, κ` are bounded; and the whole optimal solution set
`(y, x, τ, θ, s, κ)` is bounded **if and only if** the only `d` with `Aᵀd = 0` and `bᵀd = 0`
is `d = 0`.

The paper states "(HLP) has an optimal solution and its optimal solution set is bounded"
with no condition. Because `y` is free, any `d ≠ 0` with `Aᵀd = 0`, `bᵀd = 0` can be added
to the `y` of an optimal solution without changing feasibility or objective, so the printed
boundedness fails for such data (e.g. `m = n = 1`, `A = 0`, `b = 0`, `c = 0`,
`x⁰ = s⁰ = 1`, `y⁰ = 0`: every `(t, 1, 1, 0, 0, 0)` is optimal). The third conjunct
is the exact repair. Boundedness is coordinatewise in absolute value (the sup norm). -/
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (x₀ : Fin n → ℝ) (y₀ : Fin m → ℝ) (s₀ : Fin n → ℝ)
    (hx₀ : ∀ j, 0 < x₀ j) (hs₀ : ∀ j, 0 < s₀ j) :
    (∃ w, IsHLPOptimal A b c x₀ y₀ s₀ w) ∧
    (∃ R : ℝ, ∀ w, IsHLPOptimal A b c x₀ y₀ s₀ w →
      (∀ j, |w.x j| ≤ R) ∧ |w.τ| ≤ R ∧ |w.θ| ≤ R ∧ (∀ j, |w.s j| ≤ R) ∧ |w.κ| ≤ R) ∧
    ((∃ R : ℝ, ∀ w, IsHLPOptimal A b c x₀ y₀ s₀ w →
        (∀ i, |w.y i| ≤ R) ∧ (∀ j, |w.x j| ≤ R) ∧ |w.τ| ≤ R ∧ |w.θ| ≤ R ∧
        (∀ j, |w.s j| ≤ R) ∧ |w.κ| ≤ R) ↔
      ∀ d : Fin m → ℝ, Aᵀ *ᵥ d = 0 → b ⬝ᵥ d = 0 → d = 0) := by
        have hbet : ∀ L U : Set ℝ, L.Finite → U.Finite → (∀ l ∈ L, ∀ u ∈ U, l ≤ u) →
            ∃ x, (∀ l ∈ L, l ≤ x) ∧ ∀ u ∈ U, x ≤ u := by
          intro L U hL hU h
          rcases L.eq_empty_or_nonempty with rfl | hne
          · obtain ⟨x, hx⟩ := hU.bddBelow
            exact ⟨x, by simp, fun u hu => hx hu⟩
          · obtain ⟨x, hx⟩ := Real.exists_isLUB hne hL.bddAbove
            exact ⟨x, fun l hl => hx.1 hl, fun u hu => hx.2 fun l hl => h l hl u hu⟩
        have hFM : ∀ (k : ℕ) (C : Set ((Fin k → ℝ) × ℝ × ℝ)), C.Finite →
            ∃ D : Set (ℝ × ℝ), ∀ t : ℝ,
              (∃ x : Fin k → ℝ, ∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) ↔ ∀ q ∈ D, q.1 * t ≤ q.2 := by
          intro k
          induction k with
          | zero =>
            intro C _
            refine ⟨Prod.snd '' C, fun t => ⟨?_, ?_⟩⟩
            · rintro ⟨x, hx⟩ _ ⟨p, hp, rfl⟩
              simpa [dotProduct] using hx p hp
            · intro h
              refine ⟨0, fun p hp => ?_⟩
              simpa [dotProduct] using h _ ⟨p, hp, rfl⟩
          | succ k ih =>
            intro C hC
            have hsum : ∀ a x : Fin (k+1) → ℝ, a ⬝ᵥ x =
                a 0 * x 0 + (fun i : Fin k => a i.succ) ⬝ᵥ (fun i : Fin k => x i.succ) := by
              intro a x
              simp only [dotProduct]
              rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
              rfl
            let tl : ((Fin (k+1) → ℝ) × ℝ × ℝ) → ((Fin k → ℝ) × ℝ × ℝ) :=
              fun p => (fun i => p.1 i.succ, p.2.1, p.2.2)
            let comb : ((Fin (k+1) → ℝ) × ℝ × ℝ) → ((Fin (k+1) → ℝ) × ℝ × ℝ) → ((Fin k → ℝ) × ℝ × ℝ) :=
              fun p q => (fun i => p.1 0 * q.1 i.succ - q.1 0 * p.1 i.succ,
                p.1 0 * q.2.1 - q.1 0 * p.2.1, p.1 0 * q.2.2 - q.1 0 * p.2.2)
            have hcomb : ∀ p q x, (comb p q).1 ⬝ᵥ x =
                p.1 0 * ((tl q).1 ⬝ᵥ x) - q.1 0 * ((tl p).1 ⬝ᵥ x) := by
              intro p q x
              simp only [comb, tl, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
            obtain ⟨D, hD⟩ := ih (tl '' {p ∈ C | p.1 0 = 0} ∪
              Set.image2 comb {p ∈ C | 0 < p.1 0} {p ∈ C | p.1 0 < 0})
              (((hC.subset (Set.sep_subset _ _)).image _).union
                ((hC.subset (Set.sep_subset _ _)).image2 _ (hC.subset (Set.sep_subset _ _))))
            refine ⟨D, fun t => Iff.trans ⟨?_, ?_⟩ (hD t)⟩
            · rintro ⟨x, hx⟩
              refine ⟨fun i => x i.succ, ?_⟩
              rintro _ (⟨p, ⟨hp, hp0⟩, rfl⟩ | ⟨p, ⟨hp, hp0⟩, q, ⟨hq, hq0⟩, rfl⟩)
              · have h := hx p hp
                rw [hsum, hp0, zero_mul, zero_add] at h
                exact h
              · rw [hcomb]
                have h1 := hx p hp
                have h2 := hx q hq
                rw [hsum] at h1 h2
                have h3 := mul_le_mul_of_nonneg_left h1 (neg_nonneg.2 (le_of_lt hq0))
                have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt hp0)
                simp only [comb, tl]
                linarith
            · rintro ⟨x, hx⟩
              let r : ((Fin (k+1) → ℝ) × ℝ × ℝ) → ℝ := fun p => p.2.2 - p.2.1 * t - (tl p).1 ⬝ᵥ x
              obtain ⟨x0, hl, hu⟩ := hbet ((fun p => r p / p.1 0) '' {p ∈ C | p.1 0 < 0})
                ((fun p => r p / p.1 0) '' {p ∈ C | 0 < p.1 0})
                ((hC.subset (Set.sep_subset _ _)).image _) ((hC.subset (Set.sep_subset _ _)).image _) (by
                  rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩ _ ⟨p, ⟨hp, hp0⟩, rfl⟩
                  have h := hx _ (Or.inr ⟨p, ⟨hp, hp0⟩, q, ⟨hq, hq0⟩, rfl⟩)
                  rw [hcomb] at h
                  simp only [comb] at h
                  show r q / q.1 0 ≤ r p / p.1 0
                  have hq0' : q.1 0 < 0 := hq0
                  have hp0' : 0 < p.1 0 := hp0
                  rw [div_le_iff_of_neg hq0', div_mul_eq_mul_div, div_le_iff₀ hp0']
                  simp only [r]
                  linarith)
              refine ⟨Fin.cons x0 x, fun p hp => ?_⟩
              rw [hsum]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rcases lt_trichotomy (p.1 0) 0 with h0 | h0 | h0
              · have h := hl _ ⟨p, ⟨hp, h0⟩, rfl⟩
                simp only at h
                rw [div_le_iff_of_neg h0] at h
                simp only [r, tl] at h
                linarith
              · have h := hx _ (Or.inl ⟨p, ⟨hp, h0⟩, rfl⟩)
                simp only [tl] at h
                rw [h0]
                linarith
              · have h := hu _ ⟨p, ⟨hp, h0⟩, rfl⟩
                simp only at h
                rw [le_div_iff₀ h0] at h
                simp only [r, tl] at h
                linarith
        have hMIN : ∀ (k : ℕ) (C : Set ((Fin k → ℝ) × ℝ × ℝ)), C.Finite →
            (∃ (t : ℝ) (x : Fin k → ℝ), ∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) →
            (∀ (t : ℝ) (x : Fin k → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) → 0 ≤ t) →
            ∃ (t : ℝ) (x : Fin k → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) ∧
              ∀ (t' : ℝ) (x' : Fin k → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ x' + p.2.1 * t' ≤ p.2.2) → t ≤ t' := by
          intro k C hC hne hbd
          obtain ⟨D, hD⟩ := hFM k C hC
          obtain ⟨t1, x1, h1⟩ := hne
          have ht1 := (hD t1).1 ⟨x1, h1⟩
          let S : Set ℝ := {r | ∀ q ∈ D, q.1 * (-r) ≤ q.2}
          have hSne : S.Nonempty := ⟨-t1, by
            show ∀ q ∈ D, q.1 * (- -t1) ≤ q.2
            rw [neg_neg]; exact ht1⟩
          have hSb : BddAbove S := by
            refine ⟨0, fun r hr => ?_⟩
            obtain ⟨x, hx⟩ := (hD (-r)).2 hr
            have := hbd _ _ hx
            linarith
          obtain ⟨r0, hr0⟩ := Real.exists_isLUB hSne hSb
          have hr0S : ∀ q ∈ D, q.1 * (-r0) ≤ q.2 := by
            intro q hq
            rcases le_or_gt 0 q.1 with h0 | h0
            · have h2 : -t1 ≤ r0 := hr0.1 (by
                show ∀ q ∈ D, q.1 * (- -t1) ≤ q.2
                rw [neg_neg]; exact ht1)
              have h3 := ht1 q hq
              have h4 := mul_le_mul_of_nonneg_left (by linarith : -r0 ≤ t1) h0
              linarith
            · have h2 : r0 ≤ q.2 / (-q.1) := hr0.2 fun r hr => by
                have h3 : q.1 * (-r) ≤ q.2 := hr q hq
                rw [le_div_iff₀ (by linarith)]
                linarith
              rw [le_div_iff₀ (by linarith)] at h2
              linarith
          obtain ⟨x, hx⟩ := (hD (-r0)).2 hr0S
          refine ⟨-r0, x, hx, fun t' x' hx' => ?_⟩
          have h2 : -t' ≤ r0 := hr0.1 (by
            show ∀ q ∈ D, q.1 * (- -t') ≤ q.2
            rw [neg_neg]; exact (hD t').1 ⟨x', hx'⟩)
          linarith
        have hMIN' : ∀ (ι : Type) [Fintype ι] (C : Set ((ι → ℝ) × ℝ × ℝ)), C.Finite →
            (∃ (t : ℝ) (x : ι → ℝ), ∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) →
            (∀ (t : ℝ) (x : ι → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) → 0 ≤ t) →
            ∃ (t : ℝ) (x : ι → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) ∧
              ∀ (t' : ℝ) (x' : ι → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ x' + p.2.1 * t' ≤ p.2.2) → t ≤ t' := by
          intro ι _ C hC hne hbd
          let e := Fintype.equivFin ι
          let C' : Set ((Fin (Fintype.card ι) → ℝ) × ℝ × ℝ) := (fun p => (p.1 ∘ e.symm, p.2)) '' C
          have hiff : ∀ (t : ℝ) (x : Fin (Fintype.card ι) → ℝ),
              (∀ p ∈ C', p.1 ⬝ᵥ x + p.2.1 * t ≤ p.2.2) ↔
              (∀ p ∈ C, p.1 ⬝ᵥ (x ∘ e) + p.2.1 * t ≤ p.2.2) := by
            intro t x
            constructor
            · intro h p hp
              have := h _ ⟨p, hp, rfl⟩
              rw [comp_equiv_symm_dotProduct] at this
              exact this
            · rintro h _ ⟨p, hp, rfl⟩
              rw [comp_equiv_symm_dotProduct]
              exact h p hp
          have hcc : ∀ x : ι → ℝ, (x ∘ e.symm) ∘ e = x := by
            intro x; ext i; simp
          obtain ⟨t, x, hx, hmin⟩ := hMIN _ C' (hC.image _) (by
            obtain ⟨t, x, hx⟩ := hne
            refine ⟨t, x ∘ e.symm, (hiff _ _).2 ?_⟩
            rw [hcc]; exact hx) (fun t x hx => hbd t _ ((hiff _ _).1 hx))
          refine ⟨t, x ∘ e, (hiff _ _).1 hx, fun t' x' hx' => hmin t' (x' ∘ e.symm) ((hiff _ _).2 ?_)⟩
          rw [hcc]; exact hx'
        have hadj : ∀ (y : Fin m → ℝ) (x : Fin n → ℝ), (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
          intro y x
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        have hK : 0 < x₀ ⬝ᵥ s₀ + 1 := by
          have : 0 ≤ x₀ ⬝ᵥ s₀ := Finset.sum_nonneg fun j _ => (mul_pos (hx₀ j) (hs₀ j)).le
          linarith
        -- the initial point
        have hw0 : HLPFeasible A b c x₀ y₀ s₀ ⟨y₀, x₀, 1, 1, s₀, 1⟩ := by
          refine ⟨?_, ?_, ?_, ?_, fun j => (hx₀ j).le, zero_le_one, fun j => (hs₀ j).le, zero_le_one⟩
          · simp only [bBar]; ext i; simp
          · simp only [cBar]; ext i; simp; ring
          · simp only [zBar]; ring
          · simp only [zBar, bBar, cBar, sub_dotProduct]
            rw [hadj, dotProduct_comm (A *ᵥ x₀) y₀, dotProduct_comm s₀ x₀]; ring
        -- the two identities
        have hid : ∀ w, HLPFeasible A b c x₀ y₀ s₀ w →
            w.x ⬝ᵥ w.s + w.τ * w.κ = (x₀ ⬝ᵥ s₀ + 1) * w.θ ∧
            w.x ⬝ᵥ s₀ + x₀ ⬝ᵥ w.s + w.τ + w.κ = (x₀ ⬝ᵥ s₀ + 1) * (w.θ + 1) := by
          rintro ⟨y, x, τ, θ, s, κ⟩ ⟨h1, h2, h3, h4, -⟩
          simp only at h1 h2 h3 h4 ⊢
          have e1 := congrArg (fun v => y ⬝ᵥ v) h1
          have e2 := congrArg (fun v => y₀ ⬝ᵥ v) h1
          have e3 := congrArg (fun v => x ⬝ᵥ v) h2
          have e4 := congrArg (fun v => x₀ ⬝ᵥ v) h2
          have c1 := hadj y x
          have c2 := hadj y₀ x
          have c3 := hadj y x₀
          have c4 := hadj y₀ x₀
          rw [dotProduct_comm] at c1 c2 c3 c4
          simp only [bBar, cBar, zBar, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
            dotProduct_neg, dotProduct_zero, sub_dotProduct, c1, c2, c3, c4] at e1 e2 e3 e4 h3 h4
          rw [hadj] at h4
          rw [dotProduct_comm (A *ᵥ x₀) y, dotProduct_comm s₀ x] at h4
          rw [dotProduct_comm y b] at e1
          rw [dotProduct_comm y₀ b] at e2
          rw [dotProduct_comm x c] at e3
          rw [dotProduct_comm x₀ c] at e4
          constructor
          · have k1 := congrArg (fun r => τ * r) h3
            have k2 := congrArg (fun r => θ * r) h4
            linarith
          · linarith
        have hθ0 : ∀ w, HLPFeasible A b c x₀ y₀ s₀ w → 0 ≤ w.θ := by
          intro w hw
          have h := (hid w hw).1
          obtain ⟨-, -, -, -, hx, hτ, hs, hκ⟩ := hw
          have h5 : 0 ≤ w.x ⬝ᵥ w.s := Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hs j)
          have h6 := mul_nonneg hτ hκ
          exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (x₀ ⬝ᵥ s₀ + 1) * w.θ) hK
        -- boundedness on the sublevel set
        obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w, HLPFeasible A b c x₀ y₀ s₀ w → w.θ ≤ 1 →
            (∀ j, |w.x j| ≤ R) ∧ |w.τ| ≤ R ∧ |w.θ| ≤ R ∧ (∀ j, |w.s j| ≤ R) ∧ |w.κ| ≤ R := by
          set K := x₀ ⬝ᵥ s₀ + 1 with hKdef
          have hp1 : ∀ j ∈ Finset.univ, 0 ≤ 2 * K / s₀ j := fun j _ =>
            div_nonneg (by linarith) (hs₀ j).le
          have hp2 : ∀ j ∈ Finset.univ, 0 ≤ 2 * K / x₀ j := fun j _ =>
            div_nonneg (by linarith) (hx₀ j).le
          have hS1 := Finset.sum_nonneg hp1
          have hS2 := Finset.sum_nonneg hp2
          refine ⟨2 * K + 1 + ∑ j, 2 * K / s₀ j + ∑ j, 2 * K / x₀ j, by linarith, ?_⟩
          intro w hw hw1
          have h := (hid w hw).2
          have hθ := hθ0 w hw
          obtain ⟨-, -, -, -, hx, hτ, hs, hκ⟩ := hw
          have hq1 : ∀ j ∈ Finset.univ, 0 ≤ w.x j * s₀ j := fun j _ => mul_nonneg (hx j) (hs₀ j).le
          have hq2 : ∀ j ∈ Finset.univ, 0 ≤ x₀ j * w.s j := fun j _ => mul_nonneg (hx₀ j).le (hs j)
          have h5 : 0 ≤ w.x ⬝ᵥ s₀ := Finset.sum_nonneg hq1
          have h6 : 0 ≤ x₀ ⬝ᵥ w.s := Finset.sum_nonneg hq2
          have h7 : K * (w.θ + 1) ≤ 2 * K := by nlinarith
          refine ⟨fun j => ?_, ?_, ?_, fun j => ?_, ?_⟩
          · rw [abs_of_nonneg (hx j)]
            have a1 : w.x j * s₀ j ≤ w.x ⬝ᵥ s₀ := Finset.single_le_sum hq1 (Finset.mem_univ j)
            have a2 : w.x j ≤ 2 * K / s₀ j := by rw [le_div_iff₀ (hs₀ j)]; linarith
            have a3 := Finset.single_le_sum hp1 (Finset.mem_univ j)
            linarith
          · rw [abs_of_nonneg hτ]; linarith
          · rw [abs_of_nonneg hθ]; linarith
          · rw [abs_of_nonneg (hs j)]
            have a1 : x₀ j * w.s j ≤ x₀ ⬝ᵥ w.s := Finset.single_le_sum hq2 (Finset.mem_univ j)
            have a2 : w.s j ≤ 2 * K / x₀ j := by rw [le_div_iff₀ (hx₀ j)]; linarith
            have a3 := Finset.single_le_sum hp2 (Finset.mem_univ j)
            linarith
          · rw [abs_of_nonneg hκ]; linarith
        obtain ⟨hR0, hR⟩ := hR
        have hopt1 : ∀ w, IsHLPOptimal A b c x₀ y₀ s₀ w → w.θ ≤ 1 := by
          intro w hw
          have h := hw.2 _ hw0
          simp only [HLPObjective] at h
          exact le_of_mul_le_mul_left h hK
        -- existence
        have hex : ∃ w, IsHLPOptimal A b c x₀ y₀ s₀ w := by
          let mk : (Fin m → ℝ) → (Fin n → ℝ) → ℝ → (Fin m ⊕ (Fin n ⊕ Unit) → ℝ) :=
            fun y x τ => Sum.elim y (Sum.elim x (fun _ => τ))
          have hdot : ∀ a1 a2 a3 y x τ, mk a1 a2 a3 ⬝ᵥ mk y x τ = a1 ⬝ᵥ y + a2 ⬝ᵥ x + a3 * τ := by
            intro a1 a2 a3 y x τ
            simp only [mk, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
              Fintype.sum_unique, add_assoc]
          have hmk : ∀ z, ∃ y x τ, z = mk y x τ := by
            intro z
            refine ⟨fun i => z (Sum.inl i), fun i => z (Sum.inr (Sum.inl i)),
              z (Sum.inr (Sum.inr ())), ?_⟩
            ext i
            rcases i with i | i | i <;> rfl
          let z₀ := zBar b c x₀ y₀
          let cb := cBar A c y₀ s₀
          let bb := bBar A b x₀
          let K := x₀ ⬝ᵥ s₀ + 1
          let pt : (Fin m → ℝ) → (Fin n → ℝ) → ℝ → ℝ → HLPPoint m n := fun y x τ θ =>
            ⟨y, x, τ, θ, -(Aᵀ *ᵥ y) + τ • c - θ • cb, b ⬝ᵥ y - c ⬝ᵥ x + z₀ * θ⟩
          let C : Set ((Fin m ⊕ (Fin n ⊕ Unit) → ℝ) × ℝ × ℝ) :=
            Set.range (fun i => (mk 0 (A i) (-b i), bb i, 0)) ∪
            (Set.range (fun i => (mk 0 (-A i) (b i), -bb i, 0)) ∪
            (Set.range (fun j => (mk (Aᵀ j) 0 (-c j), cb j, 0)) ∪
            (Set.range (fun j => (mk 0 (-Pi.single j 1) 0, 0, 0)) ∪
            (Set.range (fun _ : Unit => (mk (-b) c 0, -z₀, 0)) ∪
            (Set.range (fun _ : Unit => (mk (-bb) cb (-z₀), 0, -K)) ∪
            (Set.range (fun _ : Unit => (mk bb (-cb) z₀, 0, K)) ∪
            Set.range (fun _ : Unit => (mk 0 0 (-1), 0, 0))))))))
          have hCf : C.Finite :=
            (Set.finite_range _).union ((Set.finite_range _).union ((Set.finite_range _).union
              ((Set.finite_range _).union ((Set.finite_range _).union ((Set.finite_range _).union
              ((Set.finite_range _).union (Set.finite_range _)))))))
          have hiff : ∀ y x τ θ, (∀ p ∈ C, p.1 ⬝ᵥ mk y x τ + p.2.1 * θ ≤ p.2.2) ↔
              HLPFeasible A b c x₀ y₀ s₀ (pt y x τ θ) := by
            intro y x τ θ
            constructor
            · intro h
              refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
              · ext i
                have h1 := h _ (Or.inl ⟨i, rfl⟩)
                have h2 := h _ (Or.inr (Or.inl ⟨i, rfl⟩))
                simp only [hdot, zero_dotProduct, neg_dotProduct] at h1 h2
                show A i ⬝ᵥ x - τ * b i + θ * bb i = 0
                linarith
              · have h1 := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(), rfl⟩))))))
                have h2 := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(), rfl⟩)))))))
                simp only [hdot, neg_dotProduct] at h1 h2
                show -(bb ⬝ᵥ y) + cb ⬝ᵥ x - z₀ * τ = -(x₀ ⬝ᵥ s₀) - 1
                simp only [K] at h1 h2
                linarith
              · intro j
                have h1 := h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
                simp only [hdot, neg_dotProduct, zero_dotProduct, single_dotProduct] at h1
                show 0 ≤ x j
                linarith
              · have h1 := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(), rfl⟩)))))))
                simp only [hdot, zero_dotProduct] at h1
                show 0 ≤ τ
                linarith
              · intro j
                have h1 := h _ (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
                simp only [hdot, zero_dotProduct] at h1
                show 0 ≤ -(Aᵀ j ⬝ᵥ y) + τ * c j - θ * cb j
                linarith
              · have h1 := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(), rfl⟩)))))
                simp only [hdot, neg_dotProduct] at h1
                show 0 ≤ b ⬝ᵥ y - c ⬝ᵥ x + z₀ * θ
                linarith
            · rintro ⟨h1, -, -, h4, hx, hτ, hs, hκ⟩
              have h1' : ∀ i, A i ⬝ᵥ x - τ * b i + θ * bb i = 0 := fun i => congrFun h1 i
              have hs' : ∀ j, 0 ≤ -(Aᵀ j ⬝ᵥ y) + τ * c j - θ * cb j := hs
              have hκ' : 0 ≤ b ⬝ᵥ y - c ⬝ᵥ x + z₀ * θ := hκ
              have h4' : -(bb ⬝ᵥ y) + cb ⬝ᵥ x - z₀ * τ = -(x₀ ⬝ᵥ s₀) - 1 := h4
              have hx' : ∀ j, 0 ≤ x j := hx
              have hτ' : 0 ≤ τ := hτ
              rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                ⟨_, rfl⟩)
              · have := h1' i
                simp only [hdot, zero_dotProduct]
                linarith
              · have := h1' i
                simp only [hdot, zero_dotProduct, neg_dotProduct]
                linarith
              · have := hs' j
                simp only [hdot, zero_dotProduct]
                linarith
              · have := hx' j
                simp only [hdot, zero_dotProduct, neg_dotProduct, single_dotProduct]
                linarith
              · simp only [hdot, neg_dotProduct]
                linarith
              · simp only [hdot, neg_dotProduct, K]
                linarith
              · simp only [hdot, neg_dotProduct, K]
                linarith
              · simp only [hdot, zero_dotProduct]
                linarith
          have hpt : ∀ w, HLPFeasible A b c x₀ y₀ s₀ w → w = pt w.y w.x w.τ w.θ := by
            rintro ⟨y, x, τ, θ, s, κ⟩ ⟨-, h2, h3, -⟩
            simp only at h2 h3
            simp only [pt, z₀, cb]
            rw [← h2, ← h3]
          obtain ⟨θ, z, hz, hmin⟩ := hMIN' _ C hCf
            ⟨1, mk y₀ x₀ 1, (hiff _ _ _ _).2 ((hpt _ hw0) ▸ hw0)⟩ (by
              intro t z hz
              obtain ⟨y, x, τ, rfl⟩ := hmk z
              exact hθ0 _ ((hiff _ _ _ _).1 hz))
          obtain ⟨y, x, τ, rfl⟩ := hmk z
          refine ⟨pt y x τ θ, (hiff _ _ _ _).1 hz, fun v hv => ?_⟩
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          have hv' := hv
          rw [hpt v hv] at hv'
          exact hmin _ _ ((hiff _ _ _ _).2 hv')
        refine ⟨hex, ⟨R, fun w hw => hR w hw.1 (hopt1 w hw)⟩, ?_, ?_⟩
        · rintro ⟨R', hR'⟩ d hd1 hd2
          obtain ⟨w, hw⟩ := hex
          have hd3 : bBar A b x₀ ⬝ᵥ d = 0 := by
            have := hadj d x₀
            rw [hd1, zero_dotProduct] at this
            simp only [bBar, sub_dotProduct, hd2]
            rw [dotProduct_comm, ← this, sub_zero]
          have hshift : ∀ t : ℝ, IsHLPOptimal A b c x₀ y₀ s₀
              ⟨w.y + t • d, w.x, w.τ, w.θ, w.s, w.κ⟩ := by
            intro t
            obtain ⟨⟨h1, h2, h3, h4, h5⟩, ho⟩ := hw
            refine ⟨⟨h1, ?_, ?_, ?_, h5⟩, ho⟩
            · simpa [mulVec_add, mulVec_smul, hd1] using h2
            · simpa [dotProduct_add, dotProduct_smul, hd2] using h3
            · simpa [dotProduct_add, dotProduct_smul, hd3] using h4
          ext i
          by_contra hne
          have hne : d i ≠ 0 := hne
          have k := (hR' _ (hshift ((R' + 1 - w.y i) / d i))).1 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at k
          rw [div_mul_cancel₀ _ hne] at k
          have := le_abs_self (w.y i + (R' + 1 - w.y i))
          linarith
        · intro hinj
          -- each coordinate of `y` is controlled by `Aᵀ y` and `b ⬝ᵥ y`
          have hcoord : ∀ i : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : Fin m → ℝ) (B : ℝ),
              (∀ j, |(Aᵀ *ᵥ y) j| ≤ B) → |b ⬝ᵥ y| ≤ B → |y i| ≤ M * B := by
            intro i
            let C : Set ((Fin m → ℝ) × ℝ × ℝ) :=
              Set.range (fun _ : Unit => (Pi.single i 1, 0, 1)) ∪
              (Set.range (fun _ : Unit => (-Pi.single i 1, 0, -1)) ∪
              (Set.range (fun j => (Aᵀ j, -1, 0)) ∪
              (Set.range (fun j => (-Aᵀ j, -1, 0)) ∪
              (Set.range (fun _ : Unit => (b, -1, 0)) ∪
              Set.range (fun _ : Unit => (-b, -1, 0))))))
            have hCf : C.Finite :=
              (Set.finite_range _).union ((Set.finite_range _).union ((Set.finite_range _).union
                ((Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _)))))
            have hiff : ∀ (t : ℝ) (y : Fin m → ℝ), (∀ p ∈ C, p.1 ⬝ᵥ y + p.2.1 * t ≤ p.2.2) ↔
                y i = 1 ∧ (∀ j, |(Aᵀ *ᵥ y) j| ≤ t) ∧ |b ⬝ᵥ y| ≤ t := by
              intro t y
              constructor
              · intro h
                refine ⟨?_, fun j => abs_le.2 ?_, abs_le.2 ?_⟩
                · have h1 := h _ (Or.inl ⟨(), rfl⟩)
                  have h2 := h _ (Or.inr (Or.inl ⟨(), rfl⟩))
                  simp only [neg_dotProduct, single_dotProduct] at h1 h2
                  linarith
                · have h1 := h _ (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
                  have h2 := h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))))
                  simp only [neg_dotProduct] at h1 h2
                  show -t ≤ Aᵀ j ⬝ᵥ y ∧ Aᵀ j ⬝ᵥ y ≤ t
                  constructor <;> linarith
                · have h1 := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(), rfl⟩)))))
                  have h2 := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(), rfl⟩)))))
                  simp only [neg_dotProduct] at h1 h2
                  constructor <;> linarith
              · rintro ⟨h1, h2, h3⟩
                have h2' : ∀ j, -t ≤ Aᵀ j ⬝ᵥ y ∧ Aᵀ j ⬝ᵥ y ≤ t := fun j => abs_le.1 (h2 j)
                have h3' := abs_le.1 h3
                rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
                · simp only [single_dotProduct]; linarith
                · simp only [neg_dotProduct, single_dotProduct]; linarith
                · have := h2' j
                  simp only; linarith [this.2]
                · have := h2' j
                  simp only [neg_dotProduct]; linarith [this.1]
                · simp only; linarith [h3'.2]
                · simp only [neg_dotProduct]; linarith [h3'.1]
            have hne : ∃ (t : ℝ) (y : Fin m → ℝ), ∀ p ∈ C, p.1 ⬝ᵥ y + p.2.1 * t ≤ p.2.2 := by
              let y : Fin m → ℝ := Pi.single i 1
              have hs := Finset.sum_nonneg (s := Finset.univ) fun j _ => abs_nonneg ((Aᵀ *ᵥ y) j)
              refine ⟨∑ j, |(Aᵀ *ᵥ y) j| + |b ⬝ᵥ y|, y, (hiff _ _).2 ⟨?_, fun j => ?_, ?_⟩⟩
              · simp [y]
              · have h := Finset.single_le_sum (f := fun j => |(Aᵀ *ᵥ y) j|) (s := Finset.univ)
                  (fun j _ => abs_nonneg _) (Finset.mem_univ j)
                have h' := abs_nonneg (b ⬝ᵥ y)
                linarith
              · linarith
            obtain ⟨t, d, hd, hmin⟩ := hMIN m C hCf hne
              (fun t y h => (abs_nonneg _).trans ((hiff _ _).1 h).2.2)
            obtain ⟨hd1, hd2, hd3⟩ := (hiff _ _).1 hd
            have ht0 : 0 < t := by
              have ht : 0 ≤ t := (abs_nonneg _).trans hd3
              rcases ht.lt_or_eq with h | h
              · exact h
              · exfalso
                subst h
                have hd0 : d = 0 := hinj d
                  (funext fun j => abs_nonpos_iff.1 (hd2 j)) (abs_nonpos_iff.1 hd3)
                rw [hd0] at hd1
                exact zero_ne_one hd1
            refine ⟨1 / t, by positivity, fun y B h1 h2 => ?_⟩
            have hB : 0 ≤ B := (abs_nonneg _).trans h2
            rcases eq_or_ne (y i) 0 with h0 | h0
            · rw [h0, abs_zero]; positivity
            · have habs : 0 < |y i| := abs_pos.2 h0
              have key : t ≤ |y i|⁻¹ * B := by
                refine hmin _ ((y i)⁻¹ • y) ((hiff _ _).2 ⟨?_, fun j => ?_, ?_⟩)
                · simp [h0]
                · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
                  exact mul_le_mul_of_nonneg_left (h1 j) (by positivity)
                · rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_inv]
                  exact mul_le_mul_of_nonneg_left h2 (by positivity)
              rw [inv_mul_eq_div, le_div_iff₀ habs] at key
              rw [one_div, inv_mul_eq_div, le_div_iff₀ ht0]
              linarith
          choose M hM0 hM using hcoord
          -- a uniform bound on `Aᵀ y` and `b ⬝ᵥ y`
          obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, IsHLPOptimal A b c x₀ y₀ s₀ w →
              (∀ j, |(Aᵀ *ᵥ w.y) j| ≤ B) ∧ |b ⬝ᵥ w.y| ≤ B := by
            have hp1 : 0 ≤ ∑ j, (R * |c j| + R * |cBar A c y₀ s₀ j|) :=
              Finset.sum_nonneg fun j _ => by positivity
            have hp2 : 0 ≤ ∑ j, |c j| * R := Finset.sum_nonneg fun j _ => by positivity
            have hp3 : 0 ≤ |zBar b c x₀ y₀| * R := by positivity
            refine ⟨∑ j, (R * |c j| + R * |cBar A c y₀ s₀ j|) + ∑ j, |c j| * R +
              |zBar b c x₀ y₀| * R + R, by linarith, fun w hw => ?_⟩
            obtain ⟨a1, a2, a3, a4, a5⟩ := hR w hw.1 (hopt1 w hw)
            obtain ⟨⟨h1, h2, h3, h4, h5⟩, -⟩ := hw
            constructor
            · intro j
              have e : (Aᵀ *ᵥ w.y) j = w.τ * c j - w.θ * cBar A c y₀ s₀ j - w.s j := by
                have := congrFun h2 j
                simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
                linarith
              have f1 : |w.τ * c j| ≤ R * |c j| := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right a2 (abs_nonneg _)
              have f2 : |w.θ * cBar A c y₀ s₀ j| ≤ R * |cBar A c y₀ s₀ j| := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
              have f3 := Finset.single_le_sum (f := fun j => R * |c j| + R * |cBar A c y₀ s₀ j|)
                (s := Finset.univ) (fun j _ => by positivity) (Finset.mem_univ j)
              have f4 := abs_le.1 f1
              have f5 := abs_le.1 f2
              have f6 := abs_le.1 (a4 j)
              rw [e, abs_le]
              constructor <;> linarith [f4.1, f4.2, f5.1, f5.2, f6.1, f6.2]
            · have e : b ⬝ᵥ w.y = w.κ + c ⬝ᵥ w.x - zBar b c x₀ y₀ * w.θ := by linarith
              have f1 : |c ⬝ᵥ w.x| ≤ ∑ j, |c j| * R := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (a1 j) (abs_nonneg _)
              have f2 : |zBar b c x₀ y₀ * w.θ| ≤ |zBar b c x₀ y₀| * R := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
              have f4 := abs_le.1 f1
              have f5 := abs_le.1 f2
              have f6 := abs_le.1 a5
              rw [e, abs_le]
              constructor <;> linarith [f4.1, f4.2, f5.1, f5.2, f6.1, f6.2]
          have hMs : 0 ≤ ∑ i, M i * B := Finset.sum_nonneg fun i _ => mul_nonneg (hM0 i) hB0
          refine ⟨R + ∑ i, M i * B, fun w hw => ?_⟩
          obtain ⟨a1, a2, a3, a4, a5⟩ := hR w hw.1 (hopt1 w hw)
          obtain ⟨b1, b2⟩ := hB w hw
          have hle : R ≤ R + ∑ i, M i * B := by linarith
          refine ⟨fun i => ?_, fun j => (a1 j).trans hle, a2.trans hle, a3.trans hle,
            fun j => (a4 j).trans hle, a5.trans hle⟩
          have g1 := hM i w.y B b1 b2
          have g2 := Finset.single_le_sum (f := fun i => M i * B) (s := Finset.univ)
            (fun i _ => mul_nonneg (hM0 i) hB0) (Finset.mem_univ i)
          linarith
