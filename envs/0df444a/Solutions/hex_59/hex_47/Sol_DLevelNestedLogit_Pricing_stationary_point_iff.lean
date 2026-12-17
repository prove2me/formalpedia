-- Prove2me | solution 1 for DLevelNestedLogit.Pricing.stationary_point_iff
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:03:56.837694+00:00
-- url     : https://prove2.me/submissions/603c984a-a5a9-46e4-97cf-5a2ea1aa2074

import Mathlib
import Definitions.hex_9d.hex_f6.Def_DLevelNestedLogit_Pricing_Revenue
set_option autoImplicit false
namespace DLevelNestedLogit.Pricing
namespace SPI

variable {n d : ℕ} {T : DLevelTree n d}

theorem weight_inr (P : Params T) (q : Fin n → ℝ) (j : T.Inner) :
    weight P q (Sum.inr j) = (∑ c ∈ T.children j, weight P q c) ^ P.η j := by
  rw [weight, Finset.sum_attach (T.children j) (fun c => weight P q c)]

theorem revenue_inr (P : Params T) (q : Fin n → ℝ) (j : T.Inner) :
    revenue P q (Sum.inr j) =
      (∑ c ∈ T.children j, weight P q c * revenue P q c) / (∑ c ∈ T.children j, weight P q c) := by
  rw [revenue, Finset.sum_attach (T.children j) (fun c => weight P q c * revenue P q c)]

theorem children_nonempty (j : T.Inner) : (T.children j).Nonempty := by
  obtain ⟨c, hc, hp⟩ := T.exists_child j
  exact ⟨c, by simp [DLevelTree.children, hc, hp]⟩

theorem mem_children {j : T.Inner} {c : T.Node} (h : c ∈ T.children j) :
    c ≠ Sum.inr T.root ∧ T.parent c = j := by
  simpa [DLevelTree.children] using h

theorem weight_pos (P : Params T) (q : Fin n → ℝ) : ∀ c : T.Node, 0 < weight P q c := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o =>
    cases o with
    | none => rw [weight]; exact Real.exp_pos _
    | some l => rw [weight]; exact Real.exp_pos _
  | inr j =>
    rw [weight_inr]
    apply Real.rpow_pos_of_pos
    apply Finset.sum_pos _ (children_nonempty j)
    intro c hc
    exact ih _ (hm ▸ T.rank_lt_of_mem_children hc) c rfl

inductive Pos (T : DLevelTree n d) : T.Node → Fin n → Prop
  | leaf (l : Fin n) : Pos T (Sum.inl (some l)) l
  | step (j : T.Inner) (c : T.Node) (l : Fin n) (hc : c ∈ T.children j) (h : Pos T c l) :
      Pos T (Sum.inr j) l

theorem pos_up (l : Fin n) : ∀ m : ℕ, ∀ j : T.Inner, T.level j = m → Pos T (Sum.inr j) l →
    Pos T (Sum.inr T.root) l := by
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro j hj hpos
  by_cases h : j = T.root
  · rw [← h]; exact hpos
  · have h1 := T.level_parent j h
    refine ih (T.level (T.parent (Sum.inr j))) (by omega) _ rfl ?_
    refine Pos.step _ (Sum.inr j) l ?_ hpos
    simp [DLevelTree.children, h]

theorem pos_root (l : Fin n) : Pos T (Sum.inr T.root) l := by
  refine pos_up l _ (T.parentOf l) rfl ?_
  refine Pos.step _ (T.productNode l) l ?_ (Pos.leaf l)
  simp [DLevelTree.children]


noncomputable def gg (P : Params T) (p : Fin n → ℝ) (l : Fin n) : ℝ :=
  1 - P.β l * (p l - uScalar P p (T.parentOf l))

def Claim (P : Params T) (p : Fin n → ℝ) (c : T.Node) : Prop :=
  ∃ (Wd Rd : (Fin n → ℝ) →L[ℝ] ℝ) (μ : Fin n → ℝ),
    HasFDerivAt (fun q => weight P q c) Wd p ∧ HasFDerivAt (fun q => revenue P q c) Rd p ∧
    (∀ l, 0 ≤ μ l) ∧ (∀ l, Pos T c l → 0 < μ l) ∧
    ∀ a : ℝ, (c ≠ Sum.inr T.root → a = uScalar P p (T.parent c)) →
      Rd + ((revenue P p c - a) / weight P p c) • Wd =
        ∑ l, (μ l * gg P p l) • (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ)

theorem claim_none (P : Params T) (p : Fin n → ℝ) : Claim P p (Sum.inl none : T.Node) := by
  refine ⟨0, 0, 0, ?_, ?_, fun l => le_refl _, ?_, ?_⟩
  · have : (fun q : Fin n → ℝ => weight P q (Sum.inl none : T.Node)) = fun _ => Real.exp P.α₀ := by
      funext q; rw [weight]
    rw [this]; exact hasFDerivAt_const _ _
  · have : (fun q : Fin n → ℝ => revenue P q (Sum.inl none : T.Node)) = fun _ => 0 := by
      funext q; rw [revenue]
    rw [this]; exact hasFDerivAt_const _ _
  · intro l h; cases h
  · intro a _; simp

theorem claim_some (P : Params T) (p : Fin n → ℝ) (l : Fin n) :
    Claim P p (Sum.inl (some l) : T.Node) := by
  classical
  have hq : HasFDerivAt (fun q : Fin n → ℝ => q l) (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply l p
  have hw : HasFDerivAt (fun q : Fin n → ℝ => weight P q (Sum.inl (some l) : T.Node))
      ((-(P.β l * weight P p (Sum.inl (some l) : T.Node))) • (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ)) p := by
    have h1 : HasFDerivAt (fun q : Fin n → ℝ => Real.exp (P.α l - P.β l * q l))
        (Real.exp (P.α l - P.β l * p l) • (-(P.β l • (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ)))) p :=
      ((hq.const_mul (P.β l)).const_sub (P.α l)).exp
    have e : (fun q : Fin n → ℝ => weight P q (Sum.inl (some l) : T.Node)) = fun q => Real.exp (P.α l - P.β l * q l) := by
      funext q; rw [weight]
    rw [e]
    convert h1 using 1
    rw [weight]
    ext v
    simp
    ring
  have hr : HasFDerivAt (fun q : Fin n → ℝ => revenue P q (Sum.inl (some l) : T.Node))
      (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) p := by
    have e : (fun q : Fin n → ℝ => revenue P q (Sum.inl (some l) : T.Node)) = fun q => q l := by
      funext q; rw [revenue]
    rw [e]; exact hq
  refine ⟨_, _, Pi.single l 1, hw, hr, ?_, ?_, ?_⟩
  · intro l'
    by_cases h : l' = l
    · subst h; simp
    · simp [Pi.single_apply, h]
  · intro l' h
    cases h
    simp
  · intro a ha
    have ha' := ha (by simp)
    have hV := weight_pos P p (Sum.inl (some l) : T.Node)
    have hrev : revenue P p (Sum.inl (some l) : T.Node) = p l := by rw [revenue]
    have hpar : T.parent (Sum.inl (some l) : T.Node) = T.parentOf l := rfl
    ext v
    simp [Finset.sum_apply, Pi.single_apply, gg, hrev, ha', hpar]
    field_simp
    ring


theorem claim_inr (P : Params T) (hP : P.Standing) (p : Fin n → ℝ) (j : T.Inner)
    (ih : ∀ c ∈ T.children j, Claim P p c) : Claim P p (Sum.inr j : T.Node) := by
  classical
  choose! W R M hW hR hM0 hMpos hD using ih
  set ch := T.children j with hch
  set S : ℝ := ∑ c ∈ ch, weight P p c with hSdef
  have hVpos : ∀ c, 0 < weight P p c := weight_pos P p
  have hSpos : 0 < S := Finset.sum_pos (fun c _ => hVpos c) (children_nonempty j)
  set Sd : (Fin n → ℝ) →L[ℝ] ℝ := ∑ c ∈ ch, W c with hSd
  set Nd : (Fin n → ℝ) →L[ℝ] ℝ := ∑ c ∈ ch, (weight P p c • R c + revenue P p c • W c) with hNd
  set N : ℝ := ∑ c ∈ ch, weight P p c * revenue P p c with hNdef
  have hS : HasFDerivAt (fun q => ∑ c ∈ ch, weight P q c) Sd p :=
    HasFDerivAt.fun_sum (fun c hc => hW c hc)
  have hN : HasFDerivAt (fun q => ∑ c ∈ ch, weight P q c * revenue P q c) Nd p :=
    HasFDerivAt.fun_sum (fun c hc => (hW c hc).fun_mul (hR c hc))
  have hRj : revenue P p (Sum.inr j) = N / S := revenue_inr P p j
  have hVj : weight P p (Sum.inr j) = S ^ P.η j := weight_inr P p j
  have hWj : HasFDerivAt (fun q => weight P q (Sum.inr j : T.Node))
      ((P.η j * S ^ (P.η j - 1)) • Sd) p := by
    have e : (fun q => weight P q (Sum.inr j : T.Node)) = fun q => (∑ c ∈ ch, weight P q c) ^ P.η j := by
      funext q; exact weight_inr P q j
    rw [e]
    exact hS.rpow_const (Or.inl hSpos.ne')
  have hinv : HasFDerivAt (fun q => (∑ c ∈ ch, weight P q c)⁻¹) ((-(S ^ 2)⁻¹) • Sd) p :=
    (hasDerivAt_inv hSpos.ne').comp_hasFDerivAt p hS
  have hRj' : HasFDerivAt (fun q => revenue P q (Sum.inr j : T.Node))
      (N • ((-(S ^ 2)⁻¹) • Sd) + S⁻¹ • Nd) p := by
    have e : (fun q => revenue P q (Sum.inr j : T.Node)) =
        fun q => (∑ c ∈ ch, weight P q c * revenue P q c) * (∑ c ∈ ch, weight P q c)⁻¹ := by
      funext q; rw [revenue_inr, div_eq_mul_inv]
    rw [e]
    exact hN.fun_mul hinv
  refine ⟨_, _, ∑ c ∈ ch, (weight P p c / S) • M c, hWj, hRj', ?_, ?_, ?_⟩
  · intro l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg (fun c hc => mul_nonneg (div_nonneg (hVpos c).le hSpos.le) (hM0 c hc l))
  · intro l hl
    cases hl with
    | step _ c _ hc hpos =>
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_pos' (fun c' hc' => mul_nonneg (div_nonneg (hVpos c').le hSpos.le) (hM0 c' hc' l)) ⟨c, hc, ?_⟩
      exact mul_pos (div_pos (hVpos c) hSpos) (hMpos c hc l hpos)
  · intro a ha
    set u := uScalar P p j with hu
    have hu' : u = P.η j * a + (1 - P.η j) * revenue P p (Sum.inr j) := by
      by_cases hj : j = T.root
      · subst hj
        have h0 : P.η T.root = 0 := hP.2.1
        have : uScalar P p T.root = expectedRevenue P p := by rw [uScalar]; simp
        rw [hu, this, h0]
        simp [expectedRevenue]
      · have := ha (by intro h; exact hj (Sum.inr.inj h))
        have e : uScalar P p j = P.η j * uScalar P p (T.parent (Sum.inr j)) + (1 - P.η j) * revenue P p (Sum.inr j) := by
          rw [uScalar]; simp [hj]
        rw [hu, e, this]
    have hchild : ∀ c ∈ ch, R c + ((revenue P p c - u) / weight P p c) • W c =
        ∑ l, (M c l * gg P p l) • (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) := by
      intro c hc
      apply hD c hc
      intro _
      obtain ⟨_, hpar⟩ := mem_children hc
      rw [hpar]
    have hsum : ∑ l, ((∑ c ∈ ch, (weight P p c / S) • M c) l * gg P p l) •
        (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) =
        ∑ c ∈ ch, (weight P p c / S) • (R c + ((revenue P p c - u) / weight P p c) • W c) := by
      have h2 : ∑ c ∈ ch, (weight P p c / S) • (R c + ((revenue P p c - u) / weight P p c) • W c) =
          ∑ c ∈ ch, (weight P p c / S) • ∑ l, (M c l * gg P p l) •
            (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) :=
        Finset.sum_congr rfl (fun c hc => by rw [hchild c hc])
      rw [h2]
      simp only [Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    ext v
    have key : ∀ c ∈ ch, weight P p c / S * (R c v + (revenue P p c - u) / weight P p c * W c v) =
        S⁻¹ * (weight P p c * R c v + revenue P p c * W c v - u * W c v) := by
      intro c hc
      have := (hVpos c).ne'
      field_simp
      ring
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hRj] at hu' ⊢
    rw [hVj, Real.rpow_sub_one hSpos.ne']
    have hrp : S ^ P.η j ≠ 0 := (Real.rpow_pos_of_pos hSpos _).ne'
    rw [hSd, hNd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu']
    have hS0 := hSpos.ne'
    field_simp
    ring


theorem claim_all (P : Params T) (hP : P.Standing) (p : Fin n → ℝ) : ∀ c : T.Node, Claim P p c := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o =>
    cases o with
    | none => exact claim_none P p
    | some l => exact claim_some P p l
  | inr j =>
    exact claim_inr P hP p j (fun c hc => ih _ (hm ▸ T.rank_lt_of_mem_children hc) c rfl)

theorem main (P : Params T) (hP : P.Standing) (p : Fin n → ℝ) :
    HasFDerivAt (expectedRevenue P) (0 : (Fin n → ℝ) →L[ℝ] ℝ) p ↔
      ∀ l : Fin n, p l = 1 / P.β l + uScalar P p (T.parentOf l) := by
  classical
  obtain ⟨Wd, Rd, μ, hW, hR, hμ0, hμpos, hD⟩ := claim_all P hP p (Sum.inr T.root)
  have hRd : Rd = ∑ l, (μ l * gg P p l) • (ContinuousLinearMap.proj l : (Fin n → ℝ) →L[ℝ] ℝ) := by
    have := hD (revenue P p (Sum.inr T.root)) (fun h => absurd rfl h)
    simpa using this
  have hF : HasFDerivAt (expectedRevenue P) Rd p := hR
  have hβ := hP.1
  constructor
  · intro h
    have h0 : (0 : (Fin n → ℝ) →L[ℝ] ℝ) = Rd := h.unique hF
    intro l
    have h1 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single l 1)) h0
    simp only [hRd] at h1
    simp [Pi.single_apply] at h1
    have hpos := hμpos l (pos_root l)
    have hg : gg P p l = 0 := by
      rcases h1 with h1 | h1
      · exact absurd h1 hpos.ne'
      · exact h1
    unfold gg at hg
    have := (hβ l).ne'
    field_simp
    nlinarith [hg]
  · intro h
    have hg : ∀ l, gg P p l = 0 := by
      intro l
      unfold gg
      have := (hβ l).ne'
      rw [h l]
      field_simp
      ring
    have : Rd = 0 := by simp [hRd, hg]
    rw [← this]
    exact hF

end SPI
end DLevelNestedLogit.Pricing

theorem solution {n d : ℕ} (T : DLevelNestedLogit.Pricing.DLevelTree n d)
    (P : DLevelNestedLogit.Pricing.Params T)
    (hP : P.Standing) (p : Fin n → ℝ) (hp : ∀ l : Fin n, 0 ≤ p l) :
    HasFDerivAt (DLevelNestedLogit.Pricing.expectedRevenue P) (0 : (Fin n → ℝ) →L[ℝ] ℝ) p ↔
      ∀ l : Fin n, p l = 1 / P.β l + DLevelNestedLogit.Pricing.uScalar P p (T.parentOf l) :=
  DLevelNestedLogit.Pricing.SPI.main P hP p
