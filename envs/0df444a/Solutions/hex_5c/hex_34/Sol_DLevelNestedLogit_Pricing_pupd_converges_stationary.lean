-- Prove2me | solution 1 for DLevelNestedLogit.Pricing.pupd_converges_stationary
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T17:27:04.538509+00:00
-- url     : https://prove2.me/submissions/36364b43-3b46-46ef-8194-bb60795ed1f6

import Mathlib
import Definitions.hex_9d.hex_c9.Def_DLevelNestedLogit_Pricing_PUPD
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
namespace PU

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

theorem sum_weight_pos (P : Params T) (q : Fin n → ℝ) (j : T.Inner) :
    0 < ∑ c ∈ T.children j, weight P q c :=
  Finset.sum_pos (fun c _ => weight_pos P q c) (children_nonempty j)

theorem eta_nonneg {P : Params T} (hP : P.Standing) (j : T.Inner) : 0 ≤ P.η j := by
  by_cases h : j = T.root
  · rw [h, hP.2.1]
  · exact (hP.2.2 j h).1.le

theorem eta_le_one {P : Params T} (hP : P.Standing) (j : T.Inner) : P.η j ≤ 1 := by
  by_cases h : j = T.root
  · rw [h, hP.2.1]; norm_num
  · exact (hP.2.2 j h).2

theorem pd_root (P : Params T) (q : Fin n → ℝ) :
    pushDownScalar P q T.root = expectedRevenue P q := by
  rw [pushDownScalar]; simp

theorem pd_inner (P : Params T) (q : Fin n → ℝ) (j : T.Inner) (h : j ≠ T.root) :
    pushDownScalar P q j = max (pushDownScalar P q (T.parent (Sum.inr j)))
      (P.η j * pushDownScalar P q (T.parent (Sum.inr j)) + (1 - P.η j) * revenue P q (Sum.inr j)) := by
  rw [pushDownScalar]; simp [h]

theorem pd_ge_parent (P : Params T) (q : Fin n → ℝ) (j : T.Inner) (h : j ≠ T.root) :
    pushDownScalar P q (T.parent (Sum.inr j)) ≤ pushDownScalar P q j := by
  rw [pd_inner P q j h]; exact le_max_left _ _

theorem weight_mono (P : Params T) (hP : P.Standing) (p q : Fin n → ℝ) (hpq : ∀ l, p l ≤ q l) :
    ∀ c : T.Node, weight P q c ≤ weight P p c := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o =>
    cases o with
    | none => simp only [weight]; exact le_refl _
    | some l =>
      simp only [weight]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (hpq l) (hP.1 l).le
      linarith
  | inr j =>
    rw [weight_inr, weight_inr]
    apply Real.rpow_le_rpow (Finset.sum_nonneg (fun c _ => (weight_pos P q c).le)) _ (eta_nonneg hP j)
    exact Finset.sum_le_sum (fun c hc => ih _ (hm ▸ T.rank_lt_of_mem_children hc) c rfl)

noncomputable def Gd (P : Params T) (p : Fin n → ℝ) (c : T.Node) (r : ℝ) : ℝ :=
  weight P p c * (revenue P p c - r)

theorem sumG (P : Params T) (p : Fin n → ℝ) (j : T.Inner) (r : ℝ) :
    ∑ e ∈ T.children j, Gd P p e r =
      (∑ e ∈ T.children j, weight P p e) * (revenue P p (Sum.inr j) - r) := by
  have hS := (sum_weight_pos P p j).ne'
  rw [revenue_inr]
  unfold Gd
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp

theorem alg (S S' R R' a η : ℝ) (hS' : 0 < S') (hSS : S' ≤ S) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hRa : a < R)
    (h : S * (R - (η * a + (1 - η) * R)) ≤ S' * (R' - (η * a + (1 - η) * R))) :
    S ^ η * (R - a) ≤ S' ^ η * (R' - a) := by
  set x := S / S' with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hS']; linarith
  have hSx : S = x * S' := by rw [hx]; field_simp
  have hAM : x ^ η ≤ η * x + (1 - η) := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := η) (w₂ := 1 - η) (p₁ := x) (p₂ := 1)
      hη0.le (by linarith) (by linarith) (by norm_num) (by ring)
    simpa using this
  have hpos : 0 < S' ^ (η - 1) := Real.rpow_pos_of_pos hS' _
  have e1 : S' ^ η = S' ^ (η - 1) * S' := by
    rw [← Real.rpow_add_one hS'.ne']; ring_nf
  have e2 : S ^ η = x ^ η * S' ^ η := by
    rw [hSx, Real.mul_rpow (by linarith) hS'.le]
  have h1 : S' ^ (η - 1) * (S * (R - (η * a + (1 - η) * R))) ≤ S' ^ (η - 1) * (S' * (R' - (η * a + (1 - η) * R))) :=
    mul_le_mul_of_nonneg_left h hpos.le
  have hRa' : 0 ≤ R - a := by linarith
  have key : S' ^ η * (R' - a) = S' ^ (η - 1) * (S' * (R' - (η * a + (1 - η) * R))) + S' ^ η * ((1 - η) * (R - a)) := by
    rw [e1]; ring
  have hlow : S' ^ (η - 1) * (S * (R - (η * a + (1 - η) * R))) = S' ^ η * x * (η * (R - a)) := by
    rw [e1, hSx]; ring
  have hS'η : 0 < S' ^ η := Real.rpow_pos_of_pos hS' _
  have : S ^ η * (R - a) ≤ S' ^ η * (R' - a) := by
    rw [key]
    have h2 : S' ^ η * x * (η * (R - a)) + S' ^ η * ((1 - η) * (R - a)) ≥ x ^ η * S' ^ η * (R - a) := by
      have : S' ^ η * (R - a) * (η * x + (1 - η) - x ^ η) ≥ 0 :=
        mul_nonneg (mul_nonneg hS'η.le hRa') (by linarith)
      nlinarith
    rw [e2]
    linarith
  exact this


section step
variable (P : Params T) (hP : P.Standing) (p q : Fin n → ℝ)
  (hpq : ∀ l, p l ≤ q l)
  (hq : ∀ l, q l = 1 / P.β l + pushDownScalar P p (T.parentOf l))

include hP hq in
theorem lem_ii : ∀ j : T.Inner, j ≠ T.root →
    pushDownScalar P p j ≤ revenue P q (Sum.inr j) := by
  intro j
  induction' hm : T.rank (Sum.inr j : T.Node) using Nat.strong_induction_on with m ih generalizing j
  intro hj
  have hS := sum_weight_pos P q j
  rw [revenue_inr, le_div_iff₀ hS, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hne, hpar⟩ := mem_children he
  have hw := weight_pos P q e
  have hre : pushDownScalar P p j ≤ revenue P q e := by
    cases e with
    | inl o =>
      cases o with
      | none =>
        exfalso
        apply hj
        rw [← hpar, T.parent_noPurchase]
      | some l =>
        rw [revenue, hq l]
        have h1 : T.parentOf l = j := hpar
        rw [h1]
        have := (hP.1 l)
        have : 0 < 1 / P.β l := by positivity
        linarith
    | inr k =>
      have hk : k ≠ T.root := fun h => hne (by rw [h])
      have := ih (T.rank (Sum.inr k)) (hm ▸ T.rank_lt_of_mem_children he) k rfl hk
      have h2 := pd_ge_parent P p k hk
      rw [hpar] at h2
      linarith
  nlinarith [mul_le_mul_of_nonneg_left hre hw.le]

include hP hpq hq in
theorem lem_E : ∀ c : T.Node, c ≠ Sum.inr T.root →
    Gd P p c (pushDownScalar P p (T.parent c)) ≤ Gd P q c (pushDownScalar P p (T.parent c)) := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  intro hc
  cases c with
  | inl o =>
    cases o with
    | none => simp [Gd, weight, revenue]
    | some l =>
      unfold Gd
      simp only [weight, revenue]
      set a := pushDownScalar P p (T.parent (Sum.inl (some l))) with ha
      have hql : q l = 1 / P.β l + a := hq l
      have hβ := hP.1 l
      have e : Real.exp (P.α l - P.β l * q l) =
          Real.exp (P.α l - P.β l * p l) * Real.exp (P.β l * (p l - a) - 1) := by
        rw [← Real.exp_add]; congr 1; rw [hql]; field_simp; ring
      have ineq : P.β l * (p l - a) ≤ Real.exp (P.β l * (p l - a) - 1) := by
        have := Real.add_one_le_exp (P.β l * (p l - a) - 1); linarith
      have hq' : q l - a = 1 / P.β l := by rw [hql]; ring
      rw [e, hq']
      have hE := Real.exp_pos (P.α l - P.β l * p l)
      calc Real.exp (P.α l - P.β l * p l) * (p l - a)
          = Real.exp (P.α l - P.β l * p l) * (P.β l * (p l - a)) * (1 / P.β l) := by
            field_simp
        _ ≤ Real.exp (P.α l - P.β l * p l) * Real.exp (P.β l * (p l - a) - 1) * (1 / P.β l) := by
            gcongr
  | inr j =>
    have hj : j ≠ T.root := fun h => hc (by rw [h])
    set a := pushDownScalar P p (T.parent (Sum.inr j)) with ha
    set t := pushDownScalar P p j with ht
    have hge : a ≤ t := pd_ge_parent P p j hj
    have hii := lem_ii P hP p q hq j hj
    have hVpos := weight_pos P p (Sum.inr j)
    have hV'pos := weight_pos P q (Sum.inr j)
    unfold Gd
    by_cases hR : revenue P p (Sum.inr j) ≤ a
    · have h1 : 0 ≤ weight P q (Sum.inr j) * (revenue P q (Sum.inr j) - a) :=
        mul_nonneg hV'pos.le (by linarith)
      have h2 : weight P p (Sum.inr j) * (revenue P p (Sum.inr j) - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hVpos.le (by linarith)
      linarith
    · push_neg at hR
      have hη1 := eta_le_one hP j
      have hη0 : 0 < P.η j := (hP.2.2 j hj).1
      have htR : t = P.η j * a + (1 - P.η j) * revenue P p (Sum.inr j) := by
        rw [ht, pd_inner P p j hj]
        apply max_eq_right
        nlinarith
      have hchild : ∀ e ∈ T.children j, Gd P p e t ≤ Gd P q e t := by
        intro e he
        obtain ⟨hne, hpar⟩ := mem_children he
        have := ih (T.rank e) (hm ▸ T.rank_lt_of_mem_children he) e rfl hne
        rwa [hpar] at this
      have hsum := Finset.sum_le_sum hchild
      rw [sumG, sumG, htR] at hsum
      rw [weight_inr, weight_inr]
      refine alg _ _ _ _ a (P.η j) (sum_weight_pos P q j) ?_ hη0 hη1 hR hsum
      exact Finset.sum_le_sum (fun e _ => weight_mono P hP p q hpq e)

include hP hpq hq in
theorem lem_R : ∀ j : T.Inner, revenue P p (Sum.inr j) ≤ revenue P q (Sum.inr j) := by
  intro j
  by_cases hj : j = T.root
  · subst hj
    have hch : ∀ e ∈ T.children T.root,
        Gd P p e (revenue P p (Sum.inr T.root)) ≤ Gd P q e (revenue P p (Sum.inr T.root)) := by
      intro e he
      obtain ⟨hne, hpar⟩ := mem_children he
      have := lem_E P hP p q hpq hq e hne
      rwa [hpar, pd_root] at this
    have hsum := Finset.sum_le_sum hch
    rw [sumG, sumG] at hsum
    have hS' := sum_weight_pos P q T.root
    by_contra hlt
    push_neg at hlt
    have := mul_pos hS' (sub_pos.mpr hlt)
    nlinarith
  · have hE := lem_E P hP p q hpq hq (Sum.inr j) (fun h => hj (Sum.inr.inj h))
    have hii := lem_ii P hP p q hq j hj
    have hge := pd_ge_parent P p j hj
    unfold Gd at hE
    by_cases hR : revenue P p (Sum.inr j) ≤ pushDownScalar P p (T.parent (Sum.inr j))
    · linarith
    · push_neg at hR
      by_contra hlt
      push_neg at hlt
      have hVle := weight_mono P hP p q hpq (Sum.inr j)
      have hVpos := weight_pos P p (Sum.inr j)
      have hV'pos := weight_pos P q (Sum.inr j)
      set a := pushDownScalar P p (T.parent (Sum.inr j))
      have h1 : weight P q (Sum.inr j) * (revenue P q (Sum.inr j) - a) <
          weight P q (Sum.inr j) * (revenue P p (Sum.inr j) - a) :=
        mul_lt_mul_of_pos_left (by linarith) hV'pos
      have h2 : weight P q (Sum.inr j) * (revenue P p (Sum.inr j) - a) ≤
          weight P p (Sum.inr j) * (revenue P p (Sum.inr j) - a) :=
        mul_le_mul_of_nonneg_right hVle (by linarith)
      linarith

include hP hpq hq in
theorem lem_pd : ∀ j : T.Inner, pushDownScalar P p j ≤ pushDownScalar P q j := by
  intro j
  induction' hm : T.level j using Nat.strong_induction_on with m ih generalizing j
  by_cases hj : j = T.root
  · subst hj
    rw [pd_root, pd_root]; exact lem_R P hP p q hpq hq T.root
  · have hlev := T.level_parent j hj
    have h0 := ih (T.level (T.parent (Sum.inr j))) (by omega) _ rfl
    have hR := lem_R P hP p q hpq hq j
    rw [pd_inner P p j hj, pd_inner P q j hj]
    have hη1 := eta_le_one hP j
    apply max_le_max h0
    have : 0 ≤ 1 - P.η j := by linarith
    have hη0 := eta_nonneg hP j
    nlinarith

end step

theorem rev_zero (P : Params T) : ∀ c : T.Node, revenue P 0 c = 0 := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o => cases o with
    | none => rw [revenue]
    | some l => rw [revenue]; rfl
  | inr j =>
    rw [revenue_inr]
    have : ∀ c ∈ T.children j, weight P 0 c * revenue P 0 c = 0 := by
      intro c hc; rw [ih _ (hm ▸ T.rank_lt_of_mem_children hc) c rfl]; simp
    rw [Finset.sum_eq_zero this]; simp

theorem pd_zero (P : Params T) (hP : P.Standing) : ∀ j : T.Inner, pushDownScalar P 0 j = 0 := by
  intro j
  induction' hm : T.level j using Nat.strong_induction_on with m ih generalizing j
  by_cases hj : j = T.root
  · subst hj; rw [pd_root, expectedRevenue, rev_zero]
  · have hlev := T.level_parent j hj
    have h0 := ih (T.level (T.parent (Sum.inr j))) (by omega) _ rfl
    rw [pd_inner P 0 j hj, h0, rev_zero]; simp

theorem pupd_mono (P : Params T) (hP : P.Standing) : ∀ s l, pupd P s l ≤ pupd P (s + 1) l := by
  intro s
  induction s with
  | zero =>
    intro l
    have hβ := hP.1 l
    show (0 : Fin n → ℝ) l ≤ 1 / P.β l + pushDownScalar P (pupd P 0) (T.parentOf l)
    have : pupd P 0 = 0 := rfl
    rw [this, pd_zero P hP]
    have : 0 < 1 / P.β l := by positivity
    simp; linarith
  | succ s ih =>
    intro l
    have hq : ∀ l, pupd P (s + 1) l = 1 / P.β l + pushDownScalar P (pupd P s) (T.parentOf l) :=
      fun l => rfl
    have := lem_pd P hP (pupd P s) (pupd P (s + 1)) ih hq (T.parentOf l)
    show pupd P (s + 1) l ≤ 1 / P.β l + pushDownScalar P (pupd P (s + 1)) (T.parentOf l)
    rw [hq l]
    linarith


theorem weight_cont (P : Params T) (hP : P.Standing) :
    ∀ c : T.Node, Continuous (fun q : Fin n → ℝ => weight P q c) := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o =>
    cases o with
    | none => simp only [weight]; exact continuous_const
    | some l =>
      simp only [weight]
      exact Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul (continuous_apply l)))
  | inr j =>
    have e : (fun q : Fin n → ℝ => weight P q (Sum.inr j : T.Node)) =
        fun q => (∑ c ∈ T.children j, weight P q c) ^ P.η j := by
      funext q; exact weight_inr P q j
    rw [e]
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (eta_nonneg hP j))
    exact continuous_finset_sum _ (fun c hc => ih _ (hm ▸ T.rank_lt_of_mem_children hc) c rfl)

theorem revenue_cont (P : Params T) (hP : P.Standing) :
    ∀ c : T.Node, Continuous (fun q : Fin n → ℝ => revenue P q c) := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o =>
    cases o with
    | none => simp only [revenue]; exact continuous_const
    | some l => simp only [revenue]; exact continuous_apply l
  | inr j =>
    have e : (fun q : Fin n → ℝ => revenue P q (Sum.inr j : T.Node)) =
        fun q => (∑ c ∈ T.children j, weight P q c * revenue P q c) / (∑ c ∈ T.children j, weight P q c) := by
      funext q; exact revenue_inr P q j
    rw [e]
    refine Continuous.div ?_ ?_ (fun q => (sum_weight_pos P q j).ne')
    · exact continuous_finset_sum _ (fun c hc => (weight_cont P hP c).mul (ih _ (hm ▸ T.rank_lt_of_mem_children hc) c rfl))
    · exact continuous_finset_sum _ (fun c hc => weight_cont P hP c)

theorem pd_cont (P : Params T) (hP : P.Standing) :
    ∀ j : T.Inner, Continuous (fun q : Fin n → ℝ => pushDownScalar P q j) := by
  intro j
  induction' hm : T.level j using Nat.strong_induction_on with m ih generalizing j
  by_cases hj : j = T.root
  · subst hj
    have e : (fun q : Fin n → ℝ => pushDownScalar P q T.root) = fun q => revenue P q (Sum.inr T.root) := by
      funext q; exact pd_root P q
    rw [e]; exact revenue_cont P hP _
  · have hlev := T.level_parent j hj
    have h0 := ih (T.level (T.parent (Sum.inr j))) (by omega) _ rfl
    have e : (fun q : Fin n → ℝ => pushDownScalar P q j) = fun q =>
        max (pushDownScalar P q (T.parent (Sum.inr j)))
          (P.η j * pushDownScalar P q (T.parent (Sum.inr j)) + (1 - P.η j) * revenue P q (Sum.inr j)) := by
      funext q; exact pd_inner P q j hj
    rw [e]
    exact h0.max ((continuous_const.mul h0).add (continuous_const.mul (revenue_cont P hP _)))

theorem step_cont (P : Params T) (hP : P.Standing) :
    Continuous (fun q : Fin n → ℝ => fun l => 1 / P.β l + pushDownScalar P q (T.parentOf l)) :=
  continuous_pi (fun l => continuous_const.add (pd_cont P hP _))

/-- fixed point of the update gives `t = u`. -/
theorem fixed_pd_eq_u (P : Params T) (hP : P.Standing) (p : Fin n → ℝ)
    (hfix : ∀ l, p l = 1 / P.β l + pushDownScalar P p (T.parentOf l)) :
    ∀ j : T.Inner, pushDownScalar P p j = uScalar P p j := by
  intro j
  induction' hm : T.level j using Nat.strong_induction_on with m ih generalizing j
  by_cases hj : j = T.root
  · subst hj; rw [pd_root, uScalar]; simp
  · have hlev := T.level_parent j hj
    have h0 := ih (T.level (T.parent (Sum.inr j))) (by omega) _ rfl
    have hii := lem_ii P hP p p hfix j hj
    have hge := pd_ge_parent P p j hj
    have hη1 := eta_le_one hP j
    have hη0 := eta_nonneg hP j
    have hpar : pushDownScalar P p (T.parent (Sum.inr j)) ≤ revenue P p (Sum.inr j) := by
      have := pd_ge_parent P p j hj
      linarith [hii]
    rw [pd_inner P p j hj, uScalar, dif_neg hj, ← h0]
    apply max_eq_right
    nlinarith

theorem limit_of_bounded (P : Params T) (hP : P.Standing) (B : ℝ) (hB : ∀ s l, pupd P s l ≤ B) :
    ∃ pstar : Fin n → ℝ, Filter.Tendsto (pupd P) Filter.atTop (nhds pstar) ∧
      ∀ l, pstar l = 1 / P.β l + pushDownScalar P pstar (T.parentOf l) := by
  have hmono : ∀ l, Monotone (fun s => pupd P s l) :=
    fun l => monotone_nat_of_le_succ (fun s => pupd_mono P hP s l)
  have hlim : ∀ l, Filter.Tendsto (fun s => pupd P s l) Filter.atTop
      (nhds (⨆ s, pupd P s l)) := by
    intro l
    exact tendsto_atTop_ciSup (hmono l) ⟨B, by rintro _ ⟨s, rfl⟩; exact hB s l⟩
  refine ⟨fun l => ⨆ s, pupd P s l, tendsto_pi_nhds.mpr hlim, ?_⟩
  set ps : Fin n → ℝ := fun l => ⨆ s, pupd P s l with hps
  have hT : Filter.Tendsto (pupd P) Filter.atTop (nhds ps) := tendsto_pi_nhds.mpr hlim
  have h2 : Filter.Tendsto (fun s => pupd P (s + 1)) Filter.atTop (nhds ps) :=
    hT.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun s => (fun l => 1 / P.β l + pushDownScalar P (pupd P s) (T.parentOf l)))
      Filter.atTop (nhds (fun l => 1 / P.β l + pushDownScalar P ps (T.parentOf l))) :=
    ((step_cont P hP).tendsto ps).comp hT
  have h4 : (fun s => pupd P (s + 1)) = (fun s => (fun l => 1 / P.β l + pushDownScalar P (pupd P s) (T.parentOf l))) := by
    funext s; rfl
  rw [h4] at h2
  have := tendsto_nhds_unique h2 h3
  intro l
  exact congrFun this l


theorem pupd_nonneg (P : Params T) (hP : P.Standing) : ∀ s l, 0 ≤ pupd P s l := by
  intro s
  induction s with
  | zero => intro l; simp [pupd]
  | succ s ih => intro l; exact le_trans (ih l) (pupd_mono P hP s l)

theorem wk_bound (P : Params T) (hP : P.Standing) :
    ∀ c : T.Node, c ≠ Sum.inr T.root → ∀ g : ℝ, 0 ≤ g → g < 1 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Fin n → ℝ, (∀ l, 0 ≤ p l) →
      weight P p c * revenue P p c ≤ K * weight P p c ^ g := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  intro hc g hg0 hg1
  cases c with
  | inl o =>
    cases o with
    | none => exact ⟨0, le_refl _, fun p _ => by simp [revenue]⟩
    | some l =>
      have hκ : 0 < (1 - g) * P.β l := mul_pos (by linarith) (hP.1 l)
      refine ⟨Real.exp ((1 - g) * P.α l) / ((1 - g) * P.β l), by positivity, fun p hp => ?_⟩
      simp only [weight, revenue]
      rw [← Real.exp_mul]
      have hpx : (1 - g) * P.β l * p l ≤ Real.exp ((1 - g) * P.β l * p l) := by
        linarith [Real.add_one_le_exp ((1 - g) * P.β l * p l)]
      have e1 : Real.exp (P.α l - P.β l * p l) = Real.exp ((1 - g) * P.α l) *
          Real.exp ((P.α l - P.β l * p l) * g) * Real.exp (-((1 - g) * P.β l * p l)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp ((1 - g) * P.β l * p l) * Real.exp (-((1 - g) * P.β l * p l)) = 1 := by
        rw [← Real.exp_add]; simp
      have hC := Real.exp_pos (-((1 - g) * P.β l * p l))
      have h3 : (1 - g) * P.β l * p l * Real.exp (-((1 - g) * P.β l * p l)) ≤ 1 := by
        calc _ ≤ Real.exp ((1 - g) * P.β l * p l) * Real.exp (-((1 - g) * P.β l * p l)) :=
              mul_le_mul_of_nonneg_right hpx hC.le
          _ = 1 := e2
      have hA := Real.exp_pos ((1 - g) * P.α l)
      have hB := Real.exp_pos ((P.α l - P.β l * p l) * g)
      have h4 : Real.exp (-((1 - g) * P.β l * p l)) * p l ≤ 1 / ((1 - g) * P.β l) := by
        rw [le_div_iff₀ hκ]; nlinarith
      rw [e1]
      calc Real.exp ((1 - g) * P.α l) * Real.exp ((P.α l - P.β l * p l) * g) *
            Real.exp (-((1 - g) * P.β l * p l)) * p l
          = Real.exp ((1 - g) * P.α l) * Real.exp ((P.α l - P.β l * p l) * g) *
            (Real.exp (-((1 - g) * P.β l * p l)) * p l) := by ring
        _ ≤ Real.exp ((1 - g) * P.α l) * Real.exp ((P.α l - P.β l * p l) * g) *
            (1 / ((1 - g) * P.β l)) := by gcongr
        _ = _ := by ring
  | inr j =>
    have hj : j ≠ T.root := fun h => hc (by rw [h])
    have hη0 : 0 < P.η j := (hP.2.2 j hj).1
    have hη1 := eta_le_one hP j
    obtain ⟨g', hg'⟩ : ∃ g' : ℝ, g' = 1 - P.η j * (1 - g) := ⟨_, rfl⟩
    have hg'0 : 0 ≤ g' := by rw [hg']; nlinarith
    have hg'1 : g' < 1 := by rw [hg']; nlinarith [mul_pos hη0 (sub_pos.mpr hg1)]
    have hch : ∀ e ∈ T.children j, ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Fin n → ℝ, (∀ l, 0 ≤ p l) →
        weight P p e * revenue P p e ≤ K * weight P p e ^ g' := by
      intro e he
      exact ih _ (hm ▸ T.rank_lt_of_mem_children he) e rfl (mem_children he).1 g' hg'0 hg'1
    choose! Kf hKf0 hKf using hch
    refine ⟨∑ e ∈ T.children j, Kf e, Finset.sum_nonneg hKf0, fun p hp => ?_⟩
    have hS : 0 < ∑ e ∈ T.children j, weight P p e := sum_weight_pos P p j
    obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ e ∈ T.children j, weight P p e := ⟨_, rfl⟩
    rw [← hSdef] at hS
    have hN : ∑ e ∈ T.children j, weight P p e * revenue P p e ≤
        (∑ e ∈ T.children j, Kf e) * S ^ g' := by
      calc _ ≤ ∑ e ∈ T.children j, Kf e * S ^ g' := Finset.sum_le_sum (fun e he => by
              calc _ ≤ Kf e * weight P p e ^ g' := hKf e he p hp
                _ ≤ Kf e * S ^ g' := by
                  apply mul_le_mul_of_nonneg_left _ (hKf0 e he)
                  apply Real.rpow_le_rpow (weight_pos P p e).le _ hg'0
                  rw [hSdef]
                  exact Finset.single_le_sum (f := fun e => weight P p e)
                    (fun e _ => (weight_pos P p e).le) he)
        _ = _ := by rw [Finset.sum_mul]
    rw [weight_inr, revenue_inr, ← hSdef]
    have key : S ^ P.η j * S ^ g' / S = S ^ (P.η j * g) := by
      rw [← Real.rpow_add hS, ← Real.rpow_sub_one hS.ne']
      congr 1; rw [hg']; ring
    have hSη : 0 ≤ S ^ P.η j := (Real.rpow_pos_of_pos hS _).le
    calc S ^ P.η j * ((∑ e ∈ T.children j, weight P p e * revenue P p e) / S)
        ≤ S ^ P.η j * (((∑ e ∈ T.children j, Kf e) * S ^ g') / S) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN hS.le) hSη
      _ = (∑ e ∈ T.children j, Kf e) * (S ^ P.η j * S ^ g' / S) := by ring
      _ = _ := by rw [key, Real.rpow_mul hS.le]


theorem root_bound (P : Params T) (hP : P.Standing) :
    ∃ K : ℝ, ∀ p : Fin n → ℝ, (∀ l, 0 ≤ p l) → expectedRevenue P p ≤ K := by
  have hch : ∀ e ∈ T.children T.root, ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Fin n → ℝ, (∀ l, 0 ≤ p l) →
      weight P p e * revenue P p e ≤ K * weight P p e ^ (0 : ℝ) :=
    fun e he => wk_bound P hP e (mem_children he).1 0 le_rfl zero_lt_one
  choose! Kf hKf0 hKf using hch
  have hnone : (Sum.inl none : T.Node) ∈ T.children T.root := by
    simp [DLevelTree.children, T.parent_noPurchase]
  have hKt : 0 ≤ ∑ e ∈ T.children T.root, Kf e := Finset.sum_nonneg hKf0
  refine ⟨(∑ e ∈ T.children T.root, Kf e) / Real.exp P.α₀, fun p hp => ?_⟩
  unfold expectedRevenue
  rw [revenue_inr]
  have hv0 : Real.exp P.α₀ ≤ ∑ e ∈ T.children T.root, weight P p e := by
    have := Finset.single_le_sum (f := fun e => weight P p e)
      (fun e _ => (weight_pos P p e).le) hnone
    simpa [weight] using this
  have hS := sum_weight_pos P p T.root
  have hex := Real.exp_pos P.α₀
  have hN : ∑ e ∈ T.children T.root, weight P p e * revenue P p e ≤ ∑ e ∈ T.children T.root, Kf e :=
    Finset.sum_le_sum fun e he => by
      have := hKf e he p hp
      simpa using this
  by_cases h : ∑ e ∈ T.children T.root, weight P p e * revenue P p e ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg h hS.le) (div_nonneg hKt hex.le)
  · push_neg at h
    calc _ ≤ (∑ e ∈ T.children T.root, weight P p e * revenue P p e) / Real.exp P.α₀ :=
          div_le_div_of_nonneg_left h.le hex hv0
      _ ≤ _ := div_le_div_of_nonneg_right hN hex.le

theorem rev_le (P : Params T) (q : Fin n → ℝ) (b : ℝ) (hb : 0 ≤ b) (hq : ∀ l, q l ≤ b) :
    ∀ c : T.Node, revenue P q c ≤ b := by
  intro c
  induction' hm : T.rank c using Nat.strong_induction_on with m ih generalizing c
  cases c with
  | inl o =>
    cases o with
    | none => rw [revenue]; exact hb
    | some l => rw [revenue]; exact hq l
  | inr j =>
    rw [revenue_inr, div_le_iff₀ (sum_weight_pos P q j), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have := ih _ (hm ▸ T.rank_lt_of_mem_children he) e rfl
    have hw := weight_pos P q e
    nlinarith

theorem pupd_bounded (P : Params T) (hP : P.Standing) : ∃ B : ℝ, ∀ s l, pupd P s l ≤ B := by
  obtain ⟨K, hK⟩ := root_bound P hP
  -- lower bound m on the etas
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image (Finset.univ : Finset T.Inner)
    (fun j => if j = T.root then (1 : ℝ) else P.η j) ⟨T.root, Finset.mem_univ _⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (if j0 = T.root then (1 : ℝ) else P.η j0) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]; split_ifs with h
    · norm_num
    · exact (hP.2.2 j0 h).1
  have hm1 : m ≤ 1 := by
    have := hj0 T.root (Finset.mem_univ _)
    rw [← hm] at this; simpa using this
  have hmη : ∀ j, j ≠ T.root → m ≤ P.η j := by
    intro j hj
    have := hj0 j (Finset.mem_univ _)
    rw [← hm] at this; simpa [hj] using this
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ, cb = ∑ l : Fin n, 1 / P.β l := ⟨_, rfl⟩
  have hβ : ∀ l, 0 < 1 / P.β l := fun l => by have := hP.1 l; positivity
  have hcb0 : 0 ≤ cb := by rw [hcb]; exact Finset.sum_nonneg (fun l _ => (hβ l).le)
  have hcbl : ∀ l, 1 / P.β l ≤ cb := fun l => by
    rw [hcb]; exact Finset.single_le_sum (f := fun l => 1 / P.β l) (fun l _ => (hβ l).le) (Finset.mem_univ l)
  obtain ⟨K', hK'⟩ : ∃ K', K' = max K 0 := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; exact le_max_right _ _
  have hKK : K ≤ K' := by rw [hK']; exact le_max_left _ _
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m ^ d := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 := by rw [hμ]; exact pow_le_one₀ hm0.le hm1
  obtain ⟨A, hA⟩ : ∃ A, A = K' + (1 - μ) * cb / μ := ⟨_, rfl⟩
  have hA0 : K' ≤ A := by
    rw [hA]; have : 0 ≤ (1 - μ) * cb / μ := div_nonneg (mul_nonneg (by linarith) hcb0) hμ0.le
    linarith
  have hAstep : ∀ s, ∀ j : T.Inner, pushDownScalar P (pupd P s) j ≤ A := by
    intro s
    induction s with
    | zero =>
      intro j
      have : pupd P 0 = 0 := rfl
      rw [this, pd_zero P hP]; linarith
    | succ s ih =>
      intro j
      obtain ⟨b, hb⟩ : ∃ b, b = cb + A := ⟨_, rfl⟩
      have hb0 : 0 ≤ b := by rw [hb]; linarith
      have hbK : K' ≤ b := by rw [hb]; linarith
      have hq : ∀ l, pupd P (s + 1) l ≤ b := by
        intro l
        show 1 / P.β l + pushDownScalar P (pupd P s) (T.parentOf l) ≤ b
        rw [hb]; linarith [hcbl l, ih (T.parentOf l)]
      have hR := rev_le P (pupd P (s + 1)) b hb0 hq
      have hlev : ∀ j : T.Inner, pushDownScalar P (pupd P (s + 1)) j ≤ b - m ^ T.level j * (b - K') := by
        intro j
        induction' hl : T.level j using Nat.strong_induction_on with L ihL generalizing j
        by_cases hj : j = T.root
        · subst hj
          rw [pd_root, ← hl, T.level_root, pow_zero, one_mul]
          have := hK (pupd P (s + 1)) (pupd_nonneg P hP (s + 1))
          linarith
        · have hlev := T.level_parent j hj
          have h0 := ihL (T.level (T.parent (Sum.inr j))) (by omega) _ rfl
          rw [pd_inner P _ j hj, ← hl, hlev, pow_succ]
          have hmL0 : 0 ≤ m ^ T.level (T.parent (Sum.inr j)) := by positivity
          have hbK0 : 0 ≤ b - K' := by linarith
          have hmL : 0 ≤ m ^ T.level (T.parent (Sum.inr j)) * (b - K') := mul_nonneg hmL0 hbK0
          have hη := hmη j hj
          have hη1 := eta_le_one hP j
          have hRj := hR (Sum.inr j)
          apply max_le
          · nlinarith
          · nlinarith
      have hfin : ∀ j, pushDownScalar P (pupd P (s + 1)) j ≤ A := by
        intro j
        have h1 := hlev j
        have h2 : μ ≤ m ^ T.level j := by
          rw [hμ]; exact pow_le_pow_of_le_one hm0.le hm1 (T.level_lt j).le
        have hbK0 : 0 ≤ b - K' := by linarith
        have h3 : b - μ * (b - K') = A := by
          rw [hb, hA]; field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_right h2 hbK0]
      exact hfin j
  refine ⟨cb + A, fun s l => ?_⟩
  cases s with
  | zero =>
    have : pupd P 0 l = 0 := rfl
    rw [this]; linarith
  | succ s =>
    show 1 / P.β l + pushDownScalar P (pupd P s) (T.parentOf l) ≤ cb + A
    linarith [hcbl l, hAstep s (T.parentOf l)]


theorem pupd_converges_stationary_of_bound {n d : ℕ} (T : DLevelNestedLogit.Pricing.DLevelTree n d)
    (P : DLevelNestedLogit.Pricing.Params T) (hP : P.Standing) (B : ℝ)
    (hB : ∀ s l, DLevelNestedLogit.Pricing.pupd P s l ≤ B) :
    ∃ pstar : Fin n → ℝ, Filter.Tendsto (DLevelNestedLogit.Pricing.pupd P) Filter.atTop (nhds pstar) ∧
      HasFDerivAt (DLevelNestedLogit.Pricing.expectedRevenue P) (0 : (Fin n → ℝ) →L[ℝ] ℝ) pstar := by
  obtain ⟨ps, hT, hfix⟩ := DLevelNestedLogit.Pricing.PU.limit_of_bounded P hP B hB
  refine ⟨ps, hT, ?_⟩
  rw [DLevelNestedLogit.Pricing.SPI.main P hP ps]
  intro l
  rw [hfix l, DLevelNestedLogit.Pricing.PU.fixed_pd_eq_u P hP ps hfix]

end PU
end DLevelNestedLogit.Pricing

theorem solution {n d : ℕ} (T : DLevelNestedLogit.Pricing.DLevelTree n d)
    (P : DLevelNestedLogit.Pricing.Params T) (hP : P.Standing) :
    ∃ pstar : Fin n → ℝ, Filter.Tendsto (DLevelNestedLogit.Pricing.pupd P) Filter.atTop (nhds pstar) ∧
      HasFDerivAt (DLevelNestedLogit.Pricing.expectedRevenue P) (0 : (Fin n → ℝ) →L[ℝ] ℝ) pstar := by
  obtain ⟨B, hB⟩ := DLevelNestedLogit.Pricing.PU.pupd_bounded P hP
  exact DLevelNestedLogit.Pricing.PU.pupd_converges_stationary_of_bound T P hP B hB
