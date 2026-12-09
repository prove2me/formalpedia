-- Prove2me | solution 1 for Noba2021.Bridges.narrowEpisodeCashCountUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:59:58.548244+00:00
-- url     : https://prove2.me/submissions/cd3c3822-3781-41d7-8a34-d6dd47cf4342

import Theorems.hex_b8.hex_0e.Thm_Noba2021_Bridges_countOfMonotoneClockPrefix
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (L R : StieltjesFunction ℝ) (ε : ℝ) (hε : 0<ε)
    (hLN : ∀ t<0,L t=0) (hRN : ∀ t<0,R t=0)
    (hg : ∀ t, L t-R t ∈ Icc 0 ε) (U D : ℕ → WithTop ℝ≥0)
    (h : ∀ i, U i≤D i ∧ D i≤U (i+1))
    (hf : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<U n)
    (hs : ∀ (i : ℕ) (s r : ℝ≥0), U i=(s:WithTop ℝ≥0) → D i=(r:WithTop ℝ≥0) → s<r)
    (hr : ∀ (i : ℕ) (r s : ℝ≥0), D i=(r:WithTop ℝ≥0) → U (i+1)=(s:WithTop ℝ≥0) → r<s)
    (h0 : ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<U 0 → L t=0 ∧ R t=0)
    (hU : ∀ (i : ℕ) (s : ℝ≥0), U i=(s:WithTop ℝ≥0) → R s=leftLim R (s:ℝ) ∧
        ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<D i → R t=R s)
    (hD : ∀ (i : ℕ) (r : ℝ≥0), D i=(r:WithTop ℝ≥0) → L r=leftLim L (r:ℝ) ∧
        ∀ (t : ℝ≥0), t≥r → (t:WithTop ℝ≥0)<U (i+1) → L t=L r) :
    ∀ t : ℝ≥0,
      ENNReal.ofReal (L t/ε) ≤ (∑' i, if U i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∧
      ENNReal.ofReal (R t/ε) ≤ (∑' i, if D i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) := by
  let f (t : ℝ≥0) := L t
  let g (t : ℝ≥0) := R t
  have hUo : Monotone U := monotone_nat_of_le_succ (fun i => (h i).1.trans (h i).2)
  have hDo : Monotone D :=
    monotone_nat_of_le_succ (fun i => (h i).2.trans (h (i+1)).1)
  have leftBound (F : StieltjesFunction ℝ) (a C : ℝ)
      (H : ∀ᶠ u in 𝓝[<]a, F u≤C) : leftLim F a≤C :=
    isClosed_Iic.mem_of_tendsto (F.mono.tendsto_leftLim a) H
  have between (T : ℕ → WithTop ℝ≥0) (n : ℕ) (s r : ℝ≥0) (hT : T n=(r:WithTop ℝ≥0))
      (hs : s<r) : ∀ᶠ u : ℝ in 𝓝[<](r:ℝ),
        s≤u.toNNReal ∧ (u.toNNReal:WithTop ℝ≥0)<T n ∧ 0≤u := by
    have hs' : (s:ℝ)<r := by exact_mod_cast hs
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs')]
      with u hu hu'
    have hpos : 0≤u := s.coe_nonneg.trans hu'.le
    have h₁ : s≤u.toNNReal := by
      exact_mod_cast (show (s:ℝ)≤(u.toNNReal:ℝ) by rw [Real.coe_toNNReal u hpos]; exact hu'.le)
    have h₂ : u.toNNReal<r := by
      exact_mod_cast (show (u.toNNReal:ℝ)<(r:ℝ) by rw [Real.coe_toNNReal u hpos]; exact hu)
    exact ⟨h₁,by rw [hT]; exact WithTop.coe_lt_coe.mpr h₂,hpos⟩
  have H (i : ℕ) : ∀ s : ℝ≥0, U i=(s:WithTop ℝ≥0) → R s≤(i:ℝ)*ε := by
    induction i with
    | zero =>
      intro s hu
      have hR := (hU 0 s hu).1
      rw [hR,Nat.cast_zero,zero_mul]
      apply leftBound
      filter_upwards [self_mem_nhdsWithin] with u hu'
      rcases lt_or_ge u 0 with hn|hn
      · rw [hRN u hn]
      · have hk : (u.toNNReal:WithTop ℝ≥0)<U 0 := by
          rw [hu]
          apply WithTop.coe_lt_coe.mpr
          exact_mod_cast (show (u.toNNReal:ℝ)<(s:ℝ) by rw [Real.coe_toNNReal u hn]; exact hu')
        have H := (h0 u.toNNReal hk).2
        rw [Real.coe_toNNReal u hn] at H
        exact le_of_eq H
    | succ i ih =>
      intro s hu
      have hDt : D i≠⊤ := by
        intro H
        have hK := (h i).2
        rw [H,hu] at hK
        exact (WithTop.coe_lt_top s).not_ge hK
      cases hd : D i with
      | top => exact (hDt hd).elim
      | coe r =>
        have hUt : U i≠⊤ := by
          intro H
          have hK := (h i).1
          rw [H,hd] at hK
          exact (WithTop.coe_lt_top r).not_ge hK
        cases hv : U i with
        | top => exact (hUt hv).elim
        | coe v =>
          have hl : L r≤((i:ℝ)+1)*ε := by
            rw [(hD i r hd).1]
            apply leftBound
            filter_upwards [between D i v r hd (hs i v r hv hd)] with t ht
            have hh := (hU i v hv).2 t.toNNReal ht.1 ht.2.1
            rw [Real.coe_toNNReal t ht.2.2] at hh
            linarith [(hg t).2,ih v hv]
          rw [(hU (i+1) s hu).1,Nat.cast_succ]
          apply leftBound
          filter_upwards [between U (i+1) r s hu (hr i r s hd hu)] with t ht
          have hh := (hD i r hd).2 t.toNNReal ht.1 ht.2.1
          rw [Real.coe_toNNReal t ht.2.2] at hh
          linarith [(hg t).1]
  have K (i : ℕ) (r : ℝ≥0) (hd : D i=(r:WithTop ℝ≥0)) : L r≤((i:ℝ)+1)*ε := by
    have hu' : U i≠⊤ := by
      intro H
      have hh := (h i).1
      rw [H,hd] at hh
      exact (WithTop.coe_lt_top r).not_ge hh
    cases hu : U i with
    | top => exact (hu' hu).elim
    | coe s =>
      rw [(hD i r hd).1]
      apply leftBound
      filter_upwards [between D i s r hd (hs i s r hu hd)] with u h'
      have hEq := (hU i s hu).2 u.toNNReal h'.1 h'.2.1
      rw [Real.coe_toNNReal u h'.2.2] at hEq
      linarith [(hg u).2,H i s hu]
  intro t
  obtain ⟨k,hk,hk',hUval⟩ := Noba2021.Bridges.countOfMonotoneClockPrefix U hUo t (hf t)
  obtain ⟨j,hj,hj',hDval⟩ := Noba2021.Bridges.countOfMonotoneClockPrefix D hDo t
    (by obtain ⟨n,hn⟩ := hf t; exact ⟨n,hn.trans_le (h n).1⟩)
  rw [hUval,hDval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast]
  have hRUpper : R t≤(j:ℝ)*ε := by
    have hDafter := hj' j le_rfl
    by_cases hBefore : (t:WithTop ℝ≥0)<U j
    · cases j with
      | zero => rw [(h0 t hBefore).2,Nat.cast_zero,zero_mul]
      | succ i =>
        have hDb := hj i (Nat.lt_succ_self _)
        cases hd : D i with
        | top =>
          rw [hd] at hDb
          exact False.elim ((WithTop.coe_lt_top t).not_ge hDb)
        | coe r =>
          have hr' : r≤t := WithTop.coe_le_coe.mp (by simpa only [hd] using hDb)
          have hh := (hD i r hd).2 t hr' hBefore
          rw [Nat.cast_succ]
          linarith [(hg (t:ℝ)).1,K i r hd]
    · have hUbefore := le_of_not_gt hBefore
      cases hu : U j with
      | top =>
        rw [hu] at hUbefore
        exact False.elim ((WithTop.coe_lt_top t).not_ge hUbefore)
      | coe s =>
        have hst : s≤t := WithTop.coe_le_coe.mp (by simpa only [hu] using hUbefore)
        rw [(hU j s hu).2 t hst hDafter]
        exact H j s hu
  have hLUpper : L t≤(k:ℝ)*ε := by
    have hUafter := hk' k le_rfl
    cases k with
    | zero => rw [(h0 t hUafter).1,Nat.cast_zero,zero_mul]
    | succ i =>
      have hUbefore := hk i (Nat.lt_succ_self _)
      rcases lt_or_ge (t:WithTop ℝ≥0) (D i) with hBefore|hBefore
      · cases hu : U i with
        | top =>
          rw [hu] at hUbefore
          exact False.elim ((WithTop.coe_lt_top t).not_ge hUbefore)
        | coe s =>
          have hst : s≤t := WithTop.coe_le_coe.mp (by simpa only [hu] using hUbefore)
          have hEq := (hU i s hu).2 t hst hBefore
          rw [Nat.cast_succ]
          linarith [(hg (t:ℝ)).2,H i s hu]
      · cases hd : D i with
        | top =>
          rw [hd] at hBefore
          exact False.elim ((WithTop.coe_lt_top t).not_ge hBefore)
        | coe r =>
          have hrt : r≤t := WithTop.coe_le_coe.mp (by simpa only [hd] using hBefore)
          rw [(hD i r hd).2 t hrt hUafter,Nat.cast_succ]
          exact K i r hd
  exact ⟨ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε).mpr hLUpper),
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε).mpr hRUpper)⟩
