-- Prove2me | solution 1 for DoubleDiagonal.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:00:04.461749+00:00
-- url     : https://prove2.me/submissions/54779c5b-9f05-4759-b491-53ae51623153

import Mathlib
import Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal
import Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold


namespace DoubleDiagonal

open Filter Topology

/-! ## Part 1: global steady states -/

/-- closed form of the global steady state with propensity `k`. -/
noncomputable def gss (a k : ℝ) : ℝ := (-a + Real.sqrt (a ^ 2 + 4 * a * k)) / (2 * k)

lemma gss_spec (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    0 < gss a k ∧ gss a k < 1 ∧ k * gss a k ^ 2 + a * gss a k - a = 0 := by
  have hq : 0 ≤ a ^ 2 + 4 * a * k := by positivity
  have hr := Real.sq_sqrt hq
  have hr0 := Real.sqrt_nonneg (a ^ 2 + 4 * a * k)
  unfold gss
  set r := Real.sqrt (a ^ 2 + 4 * a * k)
  have hra : a < r := by nlinarith
  refine ⟨by apply div_pos <;> nlinarith, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    nlinarith
  · rw [div_pow]
    field_simp
    nlinarith

lemma gss_unique (a k s : ℝ) (ha : 0 < a) (hk : 0 < k) (hs : 0 ≤ s)
    (h : k * s ^ 2 + a * s - a = 0) : s = gss a k := by
  obtain ⟨h1, _, h3⟩ := gss_spec a k ha hk
  set g := gss a k
  have : (s - g) * (k * (s + g) + a) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith

lemma isGlobal_iff (a k s : ℝ) (ha : 0 < a) (hk : 0 < k) :
    IsGlobalSteadyState a k s ↔ s = gss a k := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hd : 0 < a + k * s := by positivity
    rw [eq_div_iff hd.ne'] at h2
    exact gss_unique a k s ha hk h0 (by nlinarith)
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := gss_spec a k ha hk
    refine ⟨h1.le, h2.le, ?_⟩
    have hd : 0 < a + k * gss a k := by positivity
    rw [eq_div_iff hd.ne']
    nlinarith

lemma globalSteadyState_eq (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    globalSteadyState a k = gss a k := by
  have hex : ∃ s, IsGlobalSteadyState a k s := ⟨gss a k, (isGlobal_iff a k _ ha hk).2 rfl⟩
  exact (isGlobal_iff a k _ ha hk).1 (Classical.epsilon_spec hex)

lemma hatSC_eq (a : ℝ) (ha : 0 < a) : hatSC a = gss a 1 :=
  globalSteadyState_eq a 1 ha one_pos

lemma hatST_eq (a ε : ℝ) (ha : 0 < a) (hε : 0 < 1 + ε) : hatST a ε = gss a (1 + ε) :=
  globalSteadyState_eq a (1 + ε) ha hε

lemma hatSC_spec (a : ℝ) (ha : 0 < a) :
    0 < hatSC a ∧ hatSC a < 1 ∧ hatSC a ^ 2 + a * hatSC a - a = 0 := by
  rw [hatSC_eq a ha]
  have := gss_spec a 1 ha one_pos
  simpa using this

/-- `a` in terms of `φ = ŝ_C`. -/
lemma a_eq_of_hatSC (a : ℝ) (ha : 0 < a) : a = hatSC a ^ 2 / (1 - hatSC a) := by
  obtain ⟨h1, h2, h3⟩ := hatSC_spec a ha
  rw [eq_div_iff (by linarith)]
  linarith

lemma hatSC_of_phi (φ : ℝ) (h0 : 0 < φ) (h1 : φ < 1) : hatSC (φ ^ 2 / (1 - φ)) = φ := by
  have ha : 0 < φ ^ 2 / (1 - φ) := div_pos (by positivity) (by linarith)
  rw [hatSC_eq _ ha]
  symm
  apply gss_unique _ _ _ ha one_pos h0.le
  have hne : (1 - φ) ≠ 0 := by linarith
  field_simp
  ring

/-- `GTE(ε) = ŝ_C − ŝ_T(ε)`. -/
lemma gteEps_eq (a ε : ℝ) (ha : 0 < a) (hε : 0 < 1 + ε) :
    gteEps a ε = hatSC a - hatST a ε := by
  have h1 := (isGlobal_iff a 1 (hatSC a) ha one_pos).2 (hatSC_eq a ha)
  have h2 := (isGlobal_iff a (1 + ε) (hatST a ε) ha hε).2 (hatST_eq a ε ha hε)
  unfold gteEps
  rw [← h2.2.2]
  have := h1.2.2
  rw [one_mul] at this
  rw [← this]
  ring

lemma gss_hasDerivAt (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun ε => gss a (1 + ε)) (-(gss a 1) ^ 2 / (2 * gss a 1 + a)) 0 := by
  have hq : 0 < a ^ 2 + 4 * a * (1 + 0) := by positivity
  have h1 : HasDerivAt (fun ε : ℝ => a ^ 2 + 4 * a * (1 + ε)) (4 * a) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add 1).const_mul (4 * a)
    simpa using this.const_add (a ^ 2)
  have h2 := (h1.sqrt hq.ne').const_add (-a)
  have h3 : HasDerivAt (fun ε : ℝ => 2 * (1 + ε)) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).const_mul 2
  have h4 : HasDerivAt (fun ε => gss a (1 + ε)) _ 0 := h2.div h3 (by norm_num)
  refine h4.congr_deriv ?_
  have hr := Real.sq_sqrt hq.le
  have hr0 := Real.sqrt_nonneg (a ^ 2 + 4 * a * (1 + 0))
  set r := Real.sqrt (a ^ 2 + 4 * a * (1 + 0))
  have hra : a < r := by nlinarith
  have hr' : r ≠ 0 := by positivity
  unfold gss
  simp only [add_zero] at *
  have : 2 * ((-a + Real.sqrt (a ^ 2 + 4 * a * 1)) / (2 * 1)) + a = r := by simp [r]; ring
  rw [this]
  simp only [mul_one] at hr ⊢
  show _ = _
  have hr2 : r = Real.sqrt (a ^ 2 + 4 * a) := by simp [r]
  rw [← hr2]
  field_simp
  nlinarith

/-- derivative of the GTE at `0`, in terms of `φ = ŝ_C`. -/
lemma gteEps_hasDerivAt (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun ε => gteEps a ε) (hatSC a ^ 2 / (2 * hatSC a + a)) 0 := by
  have hev : (fun ε => gteEps a ε) =ᶠ[𝓝 0] fun ε => hatSC a - gss a (1 + ε) := by
    have : ∀ᶠ ε in 𝓝 (0:ℝ), ε ∈ Set.Ioi (-1) := Ioi_mem_nhds (by norm_num)
    filter_upwards [this] with ε hε
    have hε : 0 < 1 + ε := by simp at hε; linarith
    rw [gteEps_eq a ε ha hε, hatST_eq a ε ha hε]
  have := (gss_hasDerivAt a ha).const_sub (hatSC a)
  rw [← hatSC_eq a ha] at this
  refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 2a: the experimental steady state — clean form and uniqueness -/

lemma expSS_clean (a αL ε sC sT : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT) :
    0 < sC ∧ 0 < sT ∧ 0 < denomTreated a ε sC sT ∧ 0 < denomControl a sC sT ∧
    1 - αL - sC = sC / (2 * denomTreated a ε sC sT) + sC / (2 * denomControl a sC sT) ∧
    αL - sT = (1 + ε) * sT / (2 * denomTreated a ε sC sT) + sT / (2 * denomControl a sC sT) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨hα0, hα1⟩ := hαL
  have hD1 : 0 < denomTreated a ε sC sT := by unfold denomTreated; positivity
  have hD2 : 0 < denomControl a sC sT := by unfold denomControl; positivity
  unfold F1 at h5
  unfold F2 at h6
  have e5 : 1 - αL - sC = sC / (2 * denomTreated a ε sC sT) + sC / (2 * denomControl a sC sT) := by
    field_simp at h5 ⊢; linarith
  have e6 : αL - sT = (1 + ε) * sT / (2 * denomTreated a ε sC sT) +
      sT / (2 * denomControl a sC sT) := by
    field_simp at h6 ⊢; linarith
  refine ⟨?_, ?_, hD1, hD2, e5, e6⟩
  · rcases h1.lt_or_eq with h | h
    · exact h
    · subst h; simp at e5; linarith
  · rcases h3.lt_or_eq with h | h
    · exact h
    · subst h; simp at e6; linarith

/-- key step of the uniqueness argument. -/
lemma ratio_step (a c x y x' y' A L : ℝ) (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hl : 1 < L) (hxl : x' ≤ L * x) (hyl : y' ≤ L * y)
    (e : A - x = x / (2 * (a + x + c * y)) + x / (2 * (a + x + y)))
    (e' : A - x' = x' / (2 * (a + x' + c * y')) + x' / (2 * (a + x' + y')))
    (hxe : x' = L * x) : False := by
  have hD1 : a + x' + c * y' < L * (a + x + c * y) := by nlinarith
  have hD2 : a + x' + y' < L * (a + x + y) := by nlinarith
  have p1 : 0 < a + x' + c * y' := by positivity
  have p2 : 0 < a + x' + y' := by positivity
  have q1 : 0 < a + x + c * y := by positivity
  have q2 : 0 < a + x + y := by positivity
  have i1 : x / (2 * (a + x + c * y)) < x' / (2 * (a + x' + c * y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hxe]
    nlinarith
  have i2 : x / (2 * (a + x + y)) < x' / (2 * (a + x' + y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hxe]
    nlinarith
  nlinarith

lemma ratio_step' (a c x y x' y' A L : ℝ) (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hl : 1 < L) (hxl : x' ≤ L * x) (hyl : y' ≤ L * y)
    (e : A - y = c * y / (2 * (a + x + c * y)) + y / (2 * (a + x + y)))
    (e' : A - y' = c * y' / (2 * (a + x' + c * y')) + y' / (2 * (a + x' + y')))
    (hye : y' = L * y) : False := by
  have hD1 : a + x' + c * y' < L * (a + x + c * y) := by nlinarith
  have hD2 : a + x' + y' < L * (a + x + y) := by nlinarith
  have p1 : 0 < a + x' + c * y' := by positivity
  have p2 : 0 < a + x' + y' := by positivity
  have q1 : 0 < a + x + c * y := by positivity
  have q2 : 0 < a + x + y := by positivity
  have i1 : c * y / (2 * (a + x + c * y)) < c * y' / (2 * (a + x' + c * y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hye]
    have : 0 < c * y := by positivity
    nlinarith
  have i2 : y / (2 * (a + x + y)) < y' / (2 * (a + x' + y')) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), hye]
    nlinarith
  nlinarith

lemma expSS_le (a αL ε sC sT sC' sT' : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT)
    (h' : IsExpSteadyState a αL ε sC' sT') : sC' ≤ sC ∧ sT' ≤ sT := by
  obtain ⟨x0, y0, -, -, e1, e2⟩ := expSS_clean a αL ε sC sT ha hαL hε h
  obtain ⟨x0', y0', -, -, e1', e2'⟩ := expSS_clean a αL ε sC' sT' ha hαL hε h'
  unfold denomTreated denomControl at *
  set l := max (sC' / sC) (sT' / sT) with hl
  have hxl : sC' ≤ l * sC := by
    have : sC' / sC ≤ l := le_max_left _ _
    rwa [div_le_iff₀ x0] at this
  have hyl : sT' ≤ l * sT := by
    have : sT' / sT ≤ l := le_max_right _ _
    rwa [div_le_iff₀ y0] at this
  have hl1 : l ≤ 1 := by
    by_contra hcon
    push Not at hcon
    rcases max_choice (sC' / sC) (sT' / sT) with hm | hm
    · rw [← hl] at hm
      exact ratio_step a (1 + ε) sC sT sC' sT' (1 - αL) l ha hε x0 y0 x0' y0' hcon hxl hyl
        (by linarith [e1]) (by linarith [e1']) (by rw [hm]; field_simp)
    · rw [← hl] at hm
      exact ratio_step' a (1 + ε) sC sT sC' sT' αL l ha hε x0 y0 x0' y0' hcon hxl hyl
        (by rw [e2]) (by rw [e2']) (by rw [hm]; field_simp)
  constructor <;> nlinarith

lemma expSS_unique (a αL ε sC sT sC' sT' : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT)
    (h' : IsExpSteadyState a αL ε sC' sT') : sC' = sC ∧ sT' = sT := by
  have h1 := expSS_le a αL ε sC sT sC' sT' ha hαL hε h h'
  have h2 := expSS_le a αL ε sC' sT' sC sT ha hαL hε h' h
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

lemma expSteadyState_eq (a αL ε sC sT : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < 1 + ε) (h : IsExpSteadyState a αL ε sC sT) :
    expSC a αL ε = sC ∧ expST a αL ε = sT := by
  have hex : ∃ p : ℝ × ℝ, IsExpSteadyState a αL ε p.1 p.2 := ⟨(sC, sT), h⟩
  have hs := Classical.epsilon_spec hex
  exact expSS_unique a αL ε sC sT _ _ ha hαL hε h hs

/-! ## Part 2b: the steady state at ε = 0 -/

lemma expSS_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    IsExpSteadyState a αL 0 ((1 - αL) * hatSC a) (αL * hatSC a) := by
  obtain ⟨h0, h1, h2⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  set φ := hatSC a
  have hD : 0 < a + φ := by positivity
  have hD1 : denomTreated a 0 ((1 - αL) * φ) (αL * φ) = a + φ := by
    unfold denomTreated; ring
  have hD2 : denomControl a ((1 - αL) * φ) (αL * φ) = a + φ := by
    unfold denomControl; ring
  have key : φ / (a + φ) = 1 - φ := by
    rw [div_eq_iff hD.ne']; nlinarith
  refine ⟨by positivity, by nlinarith, by positivity, by nlinarith, ?_, ?_⟩
  · unfold F1; rw [hD1, hD2]
    have : (1 - αL) * φ / (a + φ) = (1 - αL) * (1 - φ) := by rw [mul_div_assoc, key]
    rw [this]; ring
  · unfold F2; rw [hD1, hD2]
    have : αL * φ / (a + φ) = αL * (1 - φ) := by rw [mul_div_assoc, key]
    simp only [add_zero, one_mul]
    rw [this]; ring

lemma expSC_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    expSC a αL 0 = (1 - αL) * hatSC a ∧ expST a αL 0 = αL * hatSC a :=
  expSteadyState_eq a αL 0 _ _ ha hαL (by norm_num) (expSS_zero a αL ha hαL)

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 2c: derivatives of `F₁`, `F₂` -/

lemma line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p v : E) :
    HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p

lemma fderiv_apply_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (p v : E) (c : ℝ) (hd : DifferentiableAt ℝ g p)
    (h : HasDerivAt (fun t : ℝ => g (p + t • v)) c 0) : fderiv ℝ g p v = c := by
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) (line_hasDerivAt p v) (by simp)
  exact h2.unique h

/-- three-variable partial derivatives determine the derivative. -/
lemma hasFDerivAt_of_partials3 (g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (c1 c2 c3 : ℝ)
    (hd : DifferentiableAt ℝ g p)
    (h1 : HasDerivAt (fun t => g (p.1 + t, p.2.1, p.2.2)) c1 0)
    (h2 : HasDerivAt (fun t => g (p.1, p.2.1 + t, p.2.2)) c2 0)
    (h3 : HasDerivAt (fun t => g (p.1, p.2.1, p.2.2 + t)) c3 0) :
    HasFDerivAt g (c1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      c2 • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c3 • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
  have e1 : fderiv ℝ g p (1, 0, 0) = c1 :=
    fderiv_apply_of_line g p ((1:ℝ), (0:ℝ), (0:ℝ)) c1 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((1:ℝ), (0:ℝ), (0:ℝ)))) = fun t => g (p.1 + t, p.2.1, p.2.2) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h1)
  have e2 : fderiv ℝ g p (0, 1, 0) = c2 :=
    fderiv_apply_of_line g p ((0:ℝ), (1:ℝ), (0:ℝ)) c2 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((0:ℝ), (1:ℝ), (0:ℝ)))) = fun t => g (p.1, p.2.1 + t, p.2.2) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h2)
  have e3 : fderiv ℝ g p (0, 0, 1) = c3 :=
    fderiv_apply_of_line g p ((0:ℝ), (0:ℝ), (1:ℝ)) c3 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((0:ℝ), (0:ℝ), (1:ℝ)))) = fun t => g (p.1, p.2.1, p.2.2 + t) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h3)
  convert hd.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1:ℝ), (0:ℝ), (0:ℝ)) + v.2.1 • ((0:ℝ), (1:ℝ), (0:ℝ)) +
      v.2.2 • ((0:ℝ), (0:ℝ), (1:ℝ)) := by ext <;> simp
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, e1, e2, e3]
  simp [smul_eq_mul]
  ring

/-- two-variable version. -/
lemma hasFDerivAt_of_partials2 (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c2 c3 : ℝ)
    (hd : DifferentiableAt ℝ g p)
    (h2 : HasDerivAt (fun t => g (p.1 + t, p.2)) c2 0)
    (h3 : HasDerivAt (fun t => g (p.1, p.2 + t)) c3 0) :
    HasFDerivAt g (c2 • ContinuousLinearMap.fst ℝ ℝ ℝ + c3 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have e2 : fderiv ℝ g p (1, 0) = c2 :=
    fderiv_apply_of_line g p ((1:ℝ), (0:ℝ)) c2 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((1:ℝ), (0:ℝ)))) = fun t => g (p.1 + t, p.2) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h2)
  have e3 : fderiv ℝ g p (0, 1) = c3 :=
    fderiv_apply_of_line g p ((0:ℝ), (1:ℝ)) c3 hd (by
      have hfun : (fun t : ℝ => g (p + t • ((0:ℝ), (1:ℝ)))) = fun t => g (p.1, p.2 + t) := by
        funext t; congr 1; ext <;> simp
      rw [hfun]; exact h3)
  convert hd.hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, e2, e3]
  simp [smul_eq_mul]
  ring

section partials
variable (a αL e x y : ℝ)

lemma F1_d_eps (hD1 : a + x + (1 + e) * y ≠ 0) :
    HasDerivAt (fun t => F1 a αL (e + t) x y) (x * y / (2 * (a + x + (1 + e) * y) ^ 2)) 0 := by
  have hden : HasDerivAt (fun t : ℝ => a + x + (1 + (e + t)) * y) y 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_add e).const_add 1).mul_const y
    simpa using this.const_add (a + x)
  have hq := (hasDerivAt_const (0:ℝ) x).div hden (by simpa using hD1)
  have := ((hq.const_mul (1/2)).const_sub (1 - αL - x)).sub_const ((1 - 1/2) * (x / (a + x + y)))
  unfold F1 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F1_d_x (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F1 a αL e (x + t) y)
      (-1 - (a + (1 + e) * y) / (2 * (a + x + (1 + e) * y) ^ 2)
        - (a + y) / (2 * (a + x + y) ^ 2)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add x
  have hd1 : HasDerivAt (fun t : ℝ => a + (x + t) + (1 + e) * y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const ((1 + e) * y)
  have hd2 : HasDerivAt (fun t : ℝ => a + (x + t) + y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const y
  have q1 := hx.div hd1 (by simpa using hD1)
  have q2 := hx.div hd2 (by simpa using hD2)
  have := ((hx.const_sub (1 - αL)).sub (q1.const_mul (1/2))).sub (q2.const_mul (1 - 1/2))
  unfold F1 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F1_d_y (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F1 a αL e x (y + t))
      (x * (1 + e) / (2 * (a + x + (1 + e) * y) ^ 2) + x / (2 * (a + x + y) ^ 2)) 0 := by
  have hy : HasDerivAt (fun t : ℝ => y + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add y
  have hd1 : HasDerivAt (fun t : ℝ => a + x + (1 + e) * (y + t)) (1 + e) 0 := by
    simpa using (hy.const_mul (1 + e)).const_add (a + x)
  have hd2 : HasDerivAt (fun t : ℝ => a + x + (y + t)) 1 0 := by
    simpa using hy.const_add (a + x)
  have q1 := (hasDerivAt_const (0:ℝ) x).div hd1 (by simpa using hD1)
  have q2 := (hasDerivAt_const (0:ℝ) x).div hd2 (by simpa using hD2)
  have := (((q1.const_mul (1/2)).const_sub (1 - αL - x))).sub (q2.const_mul (1 - 1/2))
  unfold F1 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F2_d_eps (hD1 : a + x + (1 + e) * y ≠ 0) :
    HasDerivAt (fun t => F2 a αL (e + t) x y)
      (-(y * (a + x)) / (2 * (a + x + (1 + e) * y) ^ 2)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (1 + (e + t)) * y) y 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add e).const_add 1).mul_const y
  have hden : HasDerivAt (fun t : ℝ => a + x + (1 + (e + t)) * y) y 0 := by
    simpa using hc.const_add (a + x)
  have hq := hc.div hden (by simpa using hD1)
  have := ((hq.const_mul (1/2)).const_sub (αL - y)).sub_const ((1 - 1/2) * (y / (a + x + y)))
  unfold F2 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F2_d_x (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F2 a αL e (x + t) y)
      ((1 + e) * y / (2 * (a + x + (1 + e) * y) ^ 2) + y / (2 * (a + x + y) ^ 2)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add x
  have hd1 : HasDerivAt (fun t : ℝ => a + (x + t) + (1 + e) * y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const ((1 + e) * y)
  have hd2 : HasDerivAt (fun t : ℝ => a + (x + t) + y) 1 0 := by
    simpa [add_assoc] using (hx.const_add a).add_const y
  have q1 := (hasDerivAt_const (0:ℝ) ((1 + e) * y)).div hd1 (by simpa using hD1)
  have q2 := (hasDerivAt_const (0:ℝ) y).div hd2 (by simpa using hD2)
  have := (((q1.const_mul (1/2)).const_sub (αL - y))).sub (q2.const_mul (1 - 1/2))
  unfold F2 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

lemma F2_d_y (hD1 : a + x + (1 + e) * y ≠ 0) (hD2 : a + x + y ≠ 0) :
    HasDerivAt (fun t => F2 a αL e x (y + t))
      (-1 - (1 + e) * (a + x) / (2 * (a + x + (1 + e) * y) ^ 2)
        - (a + x) / (2 * (a + x + y) ^ 2)) 0 := by
  have hy : HasDerivAt (fun t : ℝ => y + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add y
  have hn1 : HasDerivAt (fun t : ℝ => (1 + e) * (y + t)) (1 + e) 0 := by
    simpa using hy.const_mul (1 + e)
  have hd1 : HasDerivAt (fun t : ℝ => a + x + (1 + e) * (y + t)) (1 + e) 0 := by
    simpa using hn1.const_add (a + x)
  have hd2 : HasDerivAt (fun t : ℝ => a + x + (y + t)) 1 0 := by
    simpa using hy.const_add (a + x)
  have q1 := hn1.div hd1 (by simpa using hD1)
  have q2 := hy.div hd2 (by simpa using hD2)
  have := ((hy.const_sub αL).sub (q1.const_mul (1/2))).sub (q2.const_mul (1 - 1/2))
  unfold F2 denomTreated denomControl
  refine this.congr_deriv ?_
  simp only [add_zero]
  field_simp
  ring

end partials

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 2d: implicit function theorem for the experimental steady state -/

/-- the map `(ε, s_C, s_T) ↦ (F₁, F₂)`. -/
noncomputable def Fm (a αL : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (F1 a αL p.1 p.2.1 p.2.2, F2 a αL p.1 p.2.1 p.2.2)

/-- a 2×2 matrix as a continuous linear map. -/
noncomputable def mat2 (p q r s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma mat2_apply (p q r s : ℝ) (v : ℝ × ℝ) :
    mat2 p q r s v = (p * v.1 + q * v.2, r * v.1 + s * v.2) := by
  simp [mat2, smul_eq_mul]

lemma mat2_isInvertible (p q r s : ℝ) (hd : p * s - q * r ≠ 0) : (mat2 p q r s).IsInvertible := by
  set d := p * s - q * r
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mat2 p q r s)
    (mat2 (s / d) (-q / d) (-r / d) (p / d)) ?_ ?_, rfl⟩
  · intro v
    simp only [mat2_apply]
    ext <;> simp only <;> field_simp <;> ring
  · intro v
    simp only [mat2_apply]
    ext <;> simp only <;> field_simp <;> ring

lemma Fm_contDiffAt (a αL : ℝ) (p : ℝ × ℝ × ℝ) (hD1 : a + p.2.1 + (1 + p.1) * p.2.2 ≠ 0)
    (hD2 : a + p.2.1 + p.2.2 ≠ 0) : ContDiffAt ℝ 1 (Fm a αL) p := by
  unfold Fm F1 F2 denomTreated denomControl
  apply ContDiffAt.prodMk
  · fun_prop (disch := assumption)
  · fun_prop (disch := assumption)

/-- the derivative of `Fm` at a point `(0, x, y)`. -/
lemma Fm_hasFDerivAt (a αL x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let D := a + x + y
    HasFDerivAt (Fm a αL)
      (((x * y / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-1 - (a + y) / D ^ 2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (x / D ^ 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(y * (a + x)) / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (y / D ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (-1 - (a + x) / D ^ 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      ((0 : ℝ), x, y) := by
  intro D
  have hD : 0 < D := by positivity
  have hD1 : a + x + (1 + 0) * y ≠ 0 := by simp only [add_zero, one_mul]; exact hD.ne'
  have hD2 : a + x + y ≠ 0 := hD.ne'
  have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F1 a αL p.1 p.2.1 p.2.2) ((0:ℝ), x, y) :=
    ((Fm_contDiffAt a αL ((0:ℝ), x, y) hD1 hD2).differentiableAt one_ne_zero).fst
  have hd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => F2 a αL p.1 p.2.1 p.2.2) ((0:ℝ), x, y) :=
    ((Fm_contDiffAt a αL ((0:ℝ), x, y) hD1 hD2).differentiableAt one_ne_zero).snd
  have h1 := hasFDerivAt_of_partials3 _ ((0:ℝ), x, y) _ _ _ hd1
    (F1_d_eps a αL 0 x y hD1) (F1_d_x a αL 0 x y hD1 hD2) (F1_d_y a αL 0 x y hD1 hD2)
  have h2 := hasFDerivAt_of_partials3 _ ((0:ℝ), x, y) _ _ _ hd2
    (F2_d_eps a αL 0 x y hD1) (F2_d_x a αL 0 x y hD1 hD2) (F2_d_y a αL 0 x y hD1 hD2)
  have h := h1.prodMk h2
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have hD' : a + x + y ≠ 0 := hD.ne'
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, D]
  ext <;> simp only [add_zero, one_mul, mul_one] <;> field_simp <;> ring


/-- Corollary 2 in Cramer form: the experimental steady state is differentiable at `0`. -/
theorem expSS_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    let x := (1 - αL) * hatSC a
    let y := αL * hatSC a
    let D := a + x + y
    let A11 := -1 - (a + y) / D ^ 2
    let A12 := x / D ^ 2
    let A21 := y / D ^ 2
    let A22 := -1 - (a + x) / D ^ 2
    let B1 := x * y / (2 * D ^ 2)
    let B2 := -(y * (a + x)) / (2 * D ^ 2)
    let detJ := A11 * A22 - A12 * A21
    HasDerivAt (fun ε => expSC a αL ε) ((-B1 * A22 + B2 * A12) / detJ) 0 ∧
    HasDerivAt (fun ε => expST a αL ε) ((-B2 * A11 + B1 * A21) / detJ) 0 ∧ 0 < detJ := by
  intro x y D A11 A12 A21 A22 B1 B2 detJ
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hD : 0 < D := by positivity
  have hdet : detJ = 1 + (a + D) / D ^ 2 + a / D ^ 3 := by
    simp only [detJ, A11, A12, A21, A22]
    have hDe : D = a + x + y := rfl
    field_simp
    rw [hDe]; ring
  have hdetpos : 0 < detJ := by rw [hdet]; positivity
  set u : ℝ × ℝ × ℝ := ((0:ℝ), x, y) with hu
  have hfd := Fm_hasFDerivAt a αL x y ha hx.le hy.le
  set Lf := ((x * y / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-1 - (a + y) / D ^ 2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (x / D ^ 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(y * (a + x)) / (2 * D ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (y / D ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (-1 - (a + x) / D ^ 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hLf
  have hD1 : a + u.2.1 + (1 + u.1) * u.2.2 ≠ 0 := by
    simp only [hu, add_zero, one_mul]; exact hD.ne'
  have hD2 : a + u.2.1 + u.2.2 ≠ 0 := hD.ne'
  have hsd : HasStrictFDerivAt (Fm a αL) Lf u :=
    (Fm_contDiffAt a αL u hD1 hD2).hasStrictFDerivAt' hfd one_ne_zero
  have hT : Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = mat2 A11 A12 A21 A22 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hLf, mat2, smul_eq_mul, A11, A12, A21, A22]
  have hinv : (Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hT]; exact mat2_isInvertible _ _ _ _ hdetpos.ne'
  set ψ := hsd.implicitFunctionOfProdDomain hinv with hψ
  have hψd := hsd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  set L' := -(Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse ∘L
    (Lf ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) with hL'
  -- the derivative vector
  have hL1 : L' 1 = -((Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse
      ((Lf ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) 1)) := by rw [hL']; rfl
  have hw0 : (Lf ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (L' 1) =
      -((Lf ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) 1) := by
    rw [hL1, map_neg, hinv.self_apply_inverse]
  have hw : mat2 A11 A12 A21 A22 (L' 1) = (-B1, -B2) := by
    rw [← hT, hw0]
    simp [hLf, smul_eq_mul, B1, B2]
  have hw1 : (L' 1).1 = (-B1 * A22 + B2 * A12) / detJ ∧
      (L' 1).2 = (-B2 * A11 + B1 * A21) / detJ := by
    rw [mat2_apply] at hw
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    simp only at e1 e2
    constructor
    · rw [eq_div_iff hdetpos.ne']; simp only [detJ]; linear_combination A22 * e1 - A12 * e2
    · rw [eq_div_iff hdetpos.ne']; simp only [detJ]; linear_combination A11 * e2 - A21 * e1
  -- eventually the implicit function is the steady state
  have hFu : Fm a αL u = (0, 0) := by
    have h0 := expSS_zero a αL ha ⟨hα0, hα1⟩
    simp only [Fm, hu]
    rw [h0.2.2.2.2.1, h0.2.2.2.2.2]
  have hev := hsd.eventually_apply_implicitFunctionOfProdDomain hinv
  have hten := hsd.tendsto_implicitFunctionOfProdDomain hinv
  have hopen : Set.Ioo 0 (1 - αL) ×ˢ Set.Ioo 0 αL ∈ 𝓝 u.2 := by
    apply prod_mem_nhds
    · apply Ioo_mem_nhds hx; simp only [x]; nlinarith
    · apply Ioo_mem_nhds hy; simp only [y]; nlinarith
  have hev2 := hten.eventually hopen
  have hev3 : ∀ᶠ ε in 𝓝 (0:ℝ), ε ∈ Set.Ioi (-1) := Ioi_mem_nhds (by norm_num)
  have heq : ∀ᶠ ε in 𝓝 (0:ℝ), expSC a αL ε = (ψ ε).1 ∧ expST a αL ε = (ψ ε).2 := by
    filter_upwards [hev, hev2, hev3] with ε h1 h2 h3
    rw [hFu] at h1
    simp only [Fm, Prod.mk.injEq] at h1
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := h2
    have h3' : -1 < ε := h3
    exact expSteadyState_eq a αL ε _ _ ha ⟨hα0, hα1⟩ (by linarith)
      ⟨a1.le, a2.le, b1.le, b2.le, h1.1, h1.2⟩
  have hder := hψd.hasFDerivAt.hasDerivAt
  refine ⟨?_, ?_, hdetpos⟩
  · have := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ 0) (E := ℝ) (F := ℝ)).comp_hasDerivAt (0:ℝ) hder
    rw [← hw1.1]
    exact this.congr_of_eventuallyEq (heq.mono fun ε h => h.1)
  · have := (hasFDerivAt_snd (𝕜 := ℝ) (p := ψ 0) (E := ℝ) (F := ℝ)).comp_hasDerivAt (0:ℝ) hder
    rw [← hw1.2]
    exact this.congr_of_eventuallyEq (heq.mono fun ε h => h.2)

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 3: the estimators and their derivatives -/

lemma ddEps_eq (a αL ε : ℝ) :
    ddEps a αL ε =
      ((1 / 2) * ((1 + ε) * expST a αL ε /
          (a + expSC a αL ε + (1 + ε) * expST a αL ε)) +
        (1 - 1 / 2) * (expST a αL ε / (a + expSC a αL ε + expST a αL ε))) / αL -
      ((1 / 2) * (expSC a αL ε / (a + expSC a αL ε + (1 + ε) * expST a αL ε)) +
        (1 - 1 / 2) * (expSC a αL ε / (a + expSC a αL ε + expST a αL ε))) / (1 - αL) := by
  simp [ddEps, ddEstimator, singleCohortRate, denomTreated, denomControl]

lemma tsrnEps_eq (a αL ε : ℝ) :
    tsrnEps a αL ε =
      (1 / 2) * ((1 + ε) * expST a αL ε / (a + expSC a αL ε + (1 + ε) * expST a αL ε)) /
          (1 / 2 * αL) -
      ((1 - 1 / 2) * (expST a αL ε / (a + expSC a αL ε + expST a αL ε)) +
        (1 / 2) * (expSC a αL ε / (a + expSC a αL ε + (1 + ε) * expST a αL ε)) +
        (1 - 1 / 2) * (expSC a αL ε / (a + expSC a αL ε + expST a αL ε))) / (1 - 1 / 2 * αL) := by
  simp [tsrnEps, tsrnEstimator, singleCohortRate, denomTreated, denomControl]

/-- derivatives of the experimental steady state in terms of `φ = ŝ_C`. -/
lemma expSS_hasDerivAt_phi (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => expSC a αL ε)
      (αL * hatSC a * (αL - 1) * (hatSC a - 1) ^ 2 / (2 * (hatSC a - 2))) 0 ∧
    HasDerivAt (fun ε => expST a αL ε)
      (-αL * hatSC a * (hatSC a - 1) * (αL * hatSC a - αL - hatSC a + 2) /
        (2 * (hatSC a - 2))) 0 := by
  obtain ⟨h1, h2, hdet⟩ := expSS_hasDerivAt a αL ha hαL
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  have haφ := a_eq_of_hatSC a ha
  obtain ⟨hα0, hα1⟩ := hαL
  set φ := hatSC a
  clear_value φ
  subst haφ
  have h1φ : 1 - φ ≠ 0 := by linarith
  have h2φ : φ - 2 ≠ 0 := by linarith
  have hD : φ ^ 2 / (1 - φ) + (1 - αL) * φ + αL * φ ≠ 0 := by
    have : 0 < φ ^ 2 / (1 - φ) := div_pos (by positivity) (by linarith)
    nlinarith
  constructor
  · refine h1.congr_deriv ?_
    rw [div_eq_div_iff hdet.ne' (by positivity)]
    field_simp
    ring
  · refine h2.congr_deriv ?_
    rw [div_eq_div_iff hdet.ne' (by positivity)]
    field_simp
    ring


/-- the derivatives of the two estimators at `0`, in terms of `φ = ŝ_C`. -/
theorem estimators_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => ddEps a αL ε) (hatSC a * (1 - hatSC a) / 2) 0 ∧
    HasDerivAt (fun ε => tsrnEps a αL ε)
      ((1 - hatSC a) * (1 + hatSC a - αL) / (2 - αL)) 0 := by
  obtain ⟨hX, hY⟩ := expSS_hasDerivAt_phi a αL ha hαL
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  set X := fun ε => expSC a αL ε with hXdef
  set Y := fun ε => expST a αL ε with hYdef
  have hX0' : X 0 = (1 - αL) * hatSC a := hX0
  have hY0' : Y 0 = αL * hatSC a := hY0
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have hε : HasDerivAt (fun ε : ℝ => 1 + ε) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add 1
  have hN := hε.mul hY
  have hD1 := (hX.const_add a).add hN
  have hD2 := (hX.const_add a).add hY
  have hD1ne : a + X 0 + (1 + 0) * Y 0 ≠ 0 := by
    rw [hX0', hY0']; positivity
  have hD2ne : a + X 0 + Y 0 ≠ 0 := by
    rw [hX0', hY0']; positivity
  have q11 := hN.div hD1 hD1ne
  have q01 := hY.div hD2 hD2ne
  have q10 := hX.div hD1 hD1ne
  have q00 := hX.div hD2 hD2ne
  have hDD := (((q11.const_mul (1/2)).add (q01.const_mul (1 - 1/2))).div_const αL).sub
    (((q10.const_mul (1/2)).add (q00.const_mul (1 - 1/2))).div_const (1 - αL))
  have hTS := ((q11.const_mul (1/2)).div_const (1/2 * αL)).sub
    ((((q01.const_mul (1 - 1/2)).add (q10.const_mul (1/2))).add
      (q00.const_mul (1 - 1/2))).div_const (1 - 1/2 * αL))
  have fDD : (fun ε => ddEps a αL ε) = fun ε =>
      ((1 / 2) * ((1 + ε) * Y ε / (a + X ε + (1 + ε) * Y ε)) +
        (1 - 1 / 2) * (Y ε / (a + X ε + Y ε))) / αL -
      ((1 / 2) * (X ε / (a + X ε + (1 + ε) * Y ε)) +
        (1 - 1 / 2) * (X ε / (a + X ε + Y ε))) / (1 - αL) := funext (ddEps_eq a αL)
  have fTS : (fun ε => tsrnEps a αL ε) = fun ε =>
      (1 / 2) * ((1 + ε) * Y ε / (a + X ε + (1 + ε) * Y ε)) / (1 / 2 * αL) -
      ((1 - 1 / 2) * (Y ε / (a + X ε + Y ε)) +
        (1 / 2) * (X ε / (a + X ε + (1 + ε) * Y ε)) +
        (1 - 1 / 2) * (X ε / (a + X ε + Y ε))) / (1 - 1 / 2 * αL) := funext (tsrnEps_eq a αL)
  have haφ := a_eq_of_hatSC a ha
  constructor
  · rw [fDD]
    refine hDD.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, hX0', hY0']
    set φ := hatSC a
    clear_value φ
    subst haφ
    have h1φ : 1 - φ ≠ 0 := by linarith
    have h2φ : φ - 2 ≠ 0 := by linarith
    have h1α : 1 - αL ≠ 0 := by linarith
    have hD : φ ^ 2 / (1 - φ) + (1 - αL) * φ + αL * φ = φ / (1 - φ) := by field_simp; ring
    have hD' : φ ^ 2 / (1 - φ) + (1 - αL) * φ + (1 + 0) * (αL * φ) = φ / (1 - φ) := by
      rw [← hD]; ring
    rw [hD, hD']
    field_simp
    ring
  · rw [fTS]
    refine hTS.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, hX0', hY0']
    set φ := hatSC a
    clear_value φ
    subst haφ
    have h1φ : 1 - φ ≠ 0 := by linarith
    have h2φ : φ - 2 ≠ 0 := by linarith
    have h2α : 2 - αL ≠ 0 := by linarith
    have h2α' : 1 - 1 / 2 * αL ≠ 0 := by linarith
    have hD : φ ^ 2 / (1 - φ) + (1 - αL) * φ + αL * φ = φ / (1 - φ) := by field_simp; ring
    have hD' : φ ^ 2 / (1 - φ) + (1 - αL) * φ + (1 + 0) * (αL * φ) = φ / (1 - φ) := by
      rw [← hD]; ring
    rw [hD, hD']
    field_simp
    ring

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 4: bias coefficients and Theorems 2, 3 -/

/-- `ℬ_DD` in terms of `φ = ŝ_C`. -/
noncomputable def bDDphi (φ : ℝ) : ℝ := -(φ ^ 2 * (1 - φ)) / (2 * (2 - φ))

/-- `ℬ_TSRN` in terms of `φ = ŝ_C`. -/
noncomputable def bTSphi (φ αL : ℝ) : ℝ := (1 - φ) ^ 2 * (2 + φ - 2 * αL) / ((2 - αL) * (2 - φ))

lemma gte_deriv_phi (a : ℝ) (ha : 0 < a) :
    hatSC a ^ 2 / (2 * hatSC a + a) = hatSC a * (1 - hatSC a) / (2 - hatSC a) := by
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  have haφ := a_eq_of_hatSC a ha
  set φ := hatSC a
  clear_value φ
  subst haφ
  have h1φ : 1 - φ ≠ 0 := by linarith
  have h2φ : 2 - φ ≠ 0 := by linarith
  have : 2 * φ + φ ^ 2 / (1 - φ) = φ * (2 - φ) / (1 - φ) := by field_simp; ring
  rw [this]
  field_simp

lemma biasDD_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => biasDD a αL ε) (bDDphi (hatSC a)) 0 := by
  have h := (estimators_hasDerivAt a αL ha hαL).1.sub (gteEps_hasDerivAt a ha)
  refine h.congr_deriv ?_
  rw [gte_deriv_phi a ha]
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  have h2φ : 2 - hatSC a ≠ 0 := by linarith
  unfold bDDphi
  field_simp
  ring

lemma biasTSRN_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => biasTSRN a αL ε) (bTSphi (hatSC a) αL) 0 := by
  have h := (estimators_hasDerivAt a αL ha hαL).2.sub (gteEps_hasDerivAt a ha)
  refine h.congr_deriv ?_
  rw [gte_deriv_phi a ha]
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have h2φ : 2 - hatSC a ≠ 0 := by linarith
  have h2α : 2 - αL ≠ 0 := by linarith
  unfold bTSphi
  field_simp
  ring

lemma biasCoeffDD_eq (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    biasCoeffDD a αL = bDDphi (hatSC a) :=
  (biasDD_hasDerivAt a αL ha hαL).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

lemma biasCoeffTSRN_eq (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    biasCoeffTSRN a αL = bTSphi (hatSC a) αL :=
  (biasTSRN_hasDerivAt a αL ha hαL).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

lemma bDDphi_neg (φ : ℝ) (h0 : 0 < φ) (h1 : φ < 1) : bDDphi φ < 0 := by
  unfold bDDphi
  apply div_neg_of_neg_of_pos
  · have : 0 < φ ^ 2 * (1 - φ) := by apply mul_pos <;> nlinarith
    linarith
  · linarith

lemma bTSphi_pos (φ αL : ℝ) (h0 : 0 < φ) (h1 : φ < 1) (hα0 : 0 < αL) (hα1 : αL < 1) :
    0 < bTSphi φ αL := by
  unfold bTSphi
  apply div_pos
  · apply mul_pos (by nlinarith) (by linarith)
  · apply mul_pos <;> linarith

lemma gteEps_zero (a : ℝ) (ha : 0 < a) : gteEps a 0 = 0 := by
  rw [gteEps_eq a 0 ha (by norm_num), hatST_eq a 0 ha (by norm_num), hatSC_eq a ha]
  simp

lemma biasDD_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) : biasDD a αL 0 = 0 := by
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  unfold biasDD
  rw [ddEps_eq, gteEps_zero a ha, hX0, hY0]
  have hD : a + (1 - αL) * hatSC a + αL * hatSC a ≠ 0 := by nlinarith
  have hD' : a + (1 - αL) * hatSC a + (1 + 0) * (αL * hatSC a) ≠ 0 := by
    simp only [add_zero, one_mul]; exact hD
  have h1α : 1 - αL ≠ 0 := by linarith
  field_simp
  ring

lemma biasTSRN_zero (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    biasTSRN a αL 0 = 0 := by
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  unfold biasTSRN
  rw [tsrnEps_eq, gteEps_zero a ha, hX0, hY0]
  have hD : a + (1 - αL) * hatSC a + αL * hatSC a ≠ 0 := by nlinarith
  have hD' : a + (1 - αL) * hatSC a + (1 + 0) * (αL * hatSC a) ≠ 0 := by
    simp only [add_zero, one_mul]; exact hD
  have h1α : 1 - 1 / 2 * αL ≠ 0 := by linarith
  have h2α : 2 - αL ≠ 0 := by linarith
  field_simp
  ring

/-- sign of a function near `0⁺` from its derivative. -/
lemma eventually_neg_of_deriv (f : ℝ → ℝ) (f' : ℝ) (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hneg : f' < 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < 0 := by
  have ht := hf.tendsto_slope_zero_right
  have hev := ht.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht1 ht2
  rw [h0, sub_zero, zero_add, smul_eq_mul] at ht1
  have ht2' : 0 < t := ht2
  have := (mul_neg_iff.1 ht1)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 (not_lt.2 (inv_pos.2 ht2').le)

lemma eventually_pos_of_deriv (f : ℝ → ℝ) (f' : ℝ) (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hpos : 0 < f') : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < f ε := by
  have := eventually_neg_of_deriv (fun ε => -f ε) (-f') hf.neg (by simp [h0]) (by linarith)
  filter_upwards [this] with ε h
  linarith

lemma exists_delta_of_eventually (P : ℝ → Prop) (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), P ε) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, P ε := by
  rcases (nhdsGT_basis (0:ℝ)).eventually_iff.1 h with ⟨δ, hδ, hP⟩
  exact ⟨δ, hδ, fun ε hε => hP hε⟩

theorem theorem_2_proof (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasDD a αL ε) (biasCoeffDD a αL) (Set.Ici 0) 0 ∧
    biasCoeffDD a αL < 0 ∧
    (∀ αL' ∈ Set.Ioo (0 : ℝ) 1, biasCoeffDD a αL' = biasCoeffDD a αL) ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ddEps a αL ε < gteEps a ε := by
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [biasCoeffDD_eq a αL ha hαL]
    exact (biasDD_hasDerivAt a αL ha hαL).hasDerivWithinAt
  · rw [biasCoeffDD_eq a αL ha hαL]; exact bDDphi_neg _ hφ0 hφ1
  · intro αL' hαL'
    rw [biasCoeffDD_eq a αL ha hαL, biasCoeffDD_eq a αL' ha hαL']
  · apply exists_delta_of_eventually
    have := eventually_neg_of_deriv _ _ (biasDD_hasDerivAt a αL ha hαL) (biasDD_zero a αL ha hαL)
      (bDDphi_neg _ hφ0 hφ1)
    filter_upwards [this] with ε h
    unfold biasDD at h
    linarith

theorem theorem_3_proof (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun ε => biasTSRN a αL ε) (biasCoeffTSRN a αL) (Set.Ici 0) 0 ∧
    0 < biasCoeffTSRN a αL ∧
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, gteEps a ε < tsrnEps a αL ε := by
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  have hpos := bTSphi_pos _ αL hφ0 hφ1 hαL.1 hαL.2
  refine ⟨?_, ?_, ?_⟩
  · rw [biasCoeffTSRN_eq a αL ha hαL]
    exact (biasTSRN_hasDerivAt a αL ha hαL).hasDerivWithinAt
  · rw [biasCoeffTSRN_eq a αL ha hαL]; exact hpos
  · apply exists_delta_of_eventually
    have := eventually_pos_of_deriv _ _ (biasTSRN_hasDerivAt a αL ha hαL)
      (biasTSRN_zero a αL ha hαL) hpos
    filter_upwards [this] with ε h
    unfold biasTSRN at h
    linarith

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 5: the combined bias Ψ and its zero -/

noncomputable def rr (αL : ℝ) : ℝ := Real.sqrt (8 * αL ^ 2 - 24 * αL + 17)

noncomputable def phiStar (αL : ℝ) : ℝ := (rr αL + 2 * αL - 1) / (4 - αL)

noncomputable def aStar (αL : ℝ) : ℝ := phiStar αL ^ 2 / (1 - phiStar αL)

noncomputable def aClosed (αL : ℝ) : ℝ :=
  (4 * (2 * αL ^ 2 - 8 * αL + 7) + 4 * Real.sqrt (8 * αL ^ 2 - 24 * αL + 17)) /
    (2 * (αL - 2) * (αL - 4))

/-- the quadratic factor of Ψ. -/
def gq (φ αL : ℝ) : ℝ := (αL - 4) * φ ^ 2 + (4 * αL - 2) * φ + 4 * (1 - αL)

lemma rr_facts (αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) :
    0 < rr αL ∧ rr αL ^ 2 = 8 * αL ^ 2 - 24 * αL + 17 ∧ 1 - 2 * αL < rr αL ∧
    2 * αL - 1 < rr αL ∧ rr αL < 5 - 3 * αL := by
  have hq : 0 < 8 * αL ^ 2 - 24 * αL + 17 := by nlinarith
  have hsq : rr αL ^ 2 = 8 * αL ^ 2 - 24 * αL + 17 := Real.sq_sqrt hq.le
  have hpos : 0 < rr αL := Real.sqrt_pos.2 hq
  have hab : |1 - 2 * αL| < rr αL := by
    apply abs_lt_of_sq_lt_sq _ hpos.le
    rw [hsq]; nlinarith
  have hup : rr αL < 5 - 3 * αL := by
    have : rr αL ^ 2 < (5 - 3 * αL) ^ 2 := by rw [hsq]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
  refine ⟨hpos, hsq, ?_, ?_, hup⟩
  · exact lt_of_le_of_lt (le_abs_self _) hab
  · have := neg_abs_le (1 - 2 * αL); linarith

lemma phiStar_facts (αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) :
    0 < phiStar αL ∧ phiStar αL < 1 ∧ gq (phiStar αL) αL = 0 := by
  obtain ⟨hr0, hr2, hr3, hr4, hr5⟩ := rr_facts αL h0 h1
  have h4 : 0 < 4 - αL := by linarith
  unfold phiStar gq
  refine ⟨div_pos (by linarith) h4, (div_lt_one h4).2 (by linarith), ?_⟩
  field_simp
  linear_combination (αL - 4) * hr2

lemma gq_factor (φ αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) :
    gq φ αL = (φ - phiStar αL) * ((αL - 4) * φ - rr αL + 2 * αL - 1) := by
  have hg := (phiStar_facts αL h0 h1).2.2
  have h4 : 4 - αL ≠ 0 := by linarith
  have hs : (4 - αL) * phiStar αL = rr αL + 2 * αL - 1 := by
    unfold phiStar; field_simp
  have : gq φ αL - gq (phiStar αL) αL =
      (φ - phiStar αL) * ((αL - 4) * (φ + phiStar αL) + 4 * αL - 2) := by unfold gq; ring
  rw [hg, sub_zero] at this
  rw [this]
  congr 1
  linear_combination -hs

lemma gq_pos_iff (φ αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) (hφ : 0 ≤ φ) :
    (0 < gq φ αL ↔ φ < phiStar αL) ∧ (gq φ αL < 0 ↔ phiStar αL < φ) := by
  obtain ⟨-, -, -, hr4, -⟩ := rr_facts αL h0 h1
  rw [gq_factor φ αL h0 h1]
  have hneg : (αL - 4) * φ - rr αL + 2 * αL - 1 < 0 := by nlinarith
  constructor
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      have : 0 ≤ φ - phiStar αL := by linarith
      nlinarith
    · intro h
      exact mul_pos_of_neg_of_neg (by linarith) hneg
  · constructor
    · intro h
      by_contra hc
      push Not at hc
      have : φ - phiStar αL ≤ 0 := by linarith
      nlinarith
    · intro h
      exact mul_neg_of_pos_of_neg (by linarith) hneg

/-- Ψ in terms of φ. -/
lemma combinedBias_eq (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    combinedBias a αL =
      (1 - hatSC a) * gq (hatSC a) αL / (2 * (2 - αL) * (2 - hatSC a)) := by
  unfold combinedBias
  rw [biasCoeffDD_eq a αL ha hαL, biasCoeffTSRN_eq a αL ha hαL]
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have h2φ : 2 - hatSC a ≠ 0 := by linarith
  have h2α : 2 - αL ≠ 0 := by linarith
  unfold bDDphi bTSphi gq
  field_simp
  ring

lemma combinedBias_sign (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    (0 < combinedBias a αL ↔ hatSC a < phiStar αL) ∧
    (combinedBias a αL < 0 ↔ phiStar αL < hatSC a) ∧
    (combinedBias a αL = 0 ↔ hatSC a = phiStar αL) := by
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  obtain ⟨hα0, hα1⟩ := hαL
  have hden : 0 < 2 * (2 - αL) * (2 - hatSC a) := by
    apply mul_pos (by linarith) (by linarith)
  have h1φ : 0 < 1 - hatSC a := by linarith
  rw [combinedBias_eq a αL ha ⟨hα0, hα1⟩]
  obtain ⟨hp, hn⟩ := gq_pos_iff (hatSC a) αL hα0 hα1 hφ0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hden, ← hp]
    constructor
    · intro h; exact pos_of_mul_pos_right h h1φ.le
    · intro h; positivity
  · rw [div_neg_iff, ← hn]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact neg_of_mul_neg_right h h1φ.le
    · intro h; right; exact ⟨mul_neg_of_pos_of_neg h1φ h, hden⟩
  · rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · by_contra hc
          rcases lt_or_gt_of_ne hc with hc | hc
          · linarith [hp.2 hc]
          · linarith [hn.2 hc]
      · linarith
    · intro h
      left
      rw [h, (phiStar_facts αL hα0 hα1).2.2, mul_zero]

lemma hatSC_strictMono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : hatSC a < hatSC b ↔ a < b := by
  obtain ⟨ha0, ha1, -⟩ := hatSC_spec a ha
  obtain ⟨hb0, hb1, -⟩ := hatSC_spec b hb
  have ea := a_eq_of_hatSC a ha
  have eb := a_eq_of_hatSC b hb
  set x := hatSC a
  set y := hatSC b
  have key : ∀ u v : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → u < v →
      u ^ 2 / (1 - u) < v ^ 2 / (1 - v) := by
    intro u v hu0 hu1 hv0 hv1 huv
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have h1 : 0 < v + u * (1 - v) := by nlinarith
    nlinarith [mul_pos (sub_pos.2 huv) h1]
  constructor
  · intro h; rw [ea, eb]; exact key x y ha0 ha1 hb0 hb1 h
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := key y x hb0 hb1 ha0 ha1 hc; rw [← ea, ← eb] at this; linarith
    · rw [ea, eb, hc] at h; linarith

lemma aStar_spec (αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) :
    0 < aStar αL ∧ hatSC (aStar αL) = phiStar αL := by
  obtain ⟨hp0, hp1, -⟩ := phiStar_facts αL h0 h1
  exact ⟨div_pos (by positivity) (by linarith), hatSC_of_phi _ hp0 hp1⟩

lemma combinedBias_zero_iff (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    combinedBias a αL = 0 ↔ a = aStar αL := by
  obtain ⟨hs0, hs1⟩ := aStar_spec αL hαL.1 hαL.2
  rw [(combinedBias_sign a αL ha hαL).2.2]
  constructor
  · intro h
    rw [a_eq_of_hatSC a ha, a_eq_of_hatSC _ hs0, h, hs1]
  · intro h; rw [h, hs1]

lemma thresholdA_eq (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) : thresholdA αL = aStar αL := by
  obtain ⟨hs0, hs1⟩ := aStar_spec αL hαL.1 hαL.2
  have hex : ∃ a : ℝ, 0 < a ∧ combinedBias a αL = 0 :=
    ⟨aStar αL, hs0, (combinedBias_zero_iff _ αL hs0 hαL).2 rfl⟩
  have h := Classical.epsilon_spec hex
  exact (combinedBias_zero_iff _ αL h.1 hαL).1 h.2

lemma combinedBias_pos_iff (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    (0 < combinedBias a αL ↔ a < aStar αL) ∧ (combinedBias a αL < 0 ↔ aStar αL < a) := by
  obtain ⟨hs0, hs1⟩ := aStar_spec αL hαL.1 hαL.2
  obtain ⟨h1, h2, -⟩ := combinedBias_sign a αL ha hαL
  rw [h1, h2, ← hs1, hatSC_strictMono _ _ ha hs0, hatSC_strictMono _ _ hs0 ha]
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma aStar_eq_closed (αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) : aStar αL = aClosed αL := by
  obtain ⟨hr0, hr2, hr3, hr4, hr5⟩ := rr_facts αL h0 h1
  have h4 : 4 - αL ≠ 0 := by linarith
  have h5 : 5 - 3 * αL - rr αL ≠ 0 := by linarith
  have hden : 2 * (αL - 2) * (αL - 4) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  have hφ : 1 - phiStar αL = (5 - 3 * αL - rr αL) / (4 - αL) := by
    unfold phiStar; field_simp; ring
  unfold aStar aClosed
  rw [hφ]
  change _ = (4 * (2 * αL ^ 2 - 8 * αL + 7) + 4 * rr αL) / (2 * (αL - 2) * (αL - 4))
  unfold phiStar
  have e : (rr αL + 2 * αL - 1) ^ 2 / (4 - αL) ^ 2 / ((5 - 3 * αL - rr αL) / (4 - αL)) =
      (rr αL + 2 * αL - 1) ^ 2 / ((4 - αL) * (5 - 3 * αL - rr αL)) := by
    field_simp
  rw [div_pow, e, div_eq_div_iff (mul_ne_zero h4 h5) hden]
  linear_combination (2 * (αL - 4) ^ 2) * hr2

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Part 6: comparisons of absolute biases, Theorem 4 -/

lemma sum_bias_hasDerivAt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun ε => biasTSRN a αL ε + biasDD a αL ε) (combinedBias a αL) 0 := by
  have h := (biasTSRN_hasDerivAt a αL ha hαL).add (biasDD_hasDerivAt a αL ha hαL)
  refine h.congr_deriv ?_
  unfold combinedBias
  rw [biasCoeffDD_eq a αL ha hαL, biasCoeffTSRN_eq a αL ha hαL]
  ring

lemma signs_eventually (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), biasDD a αL ε < 0) ∧ (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < biasTSRN a αL ε) := by
  obtain ⟨hφ0, hφ1, -⟩ := hatSC_spec a ha
  exact ⟨eventually_neg_of_deriv _ _ (biasDD_hasDerivAt a αL ha hαL) (biasDD_zero a αL ha hαL)
      (bDDphi_neg _ hφ0 hφ1),
    eventually_pos_of_deriv _ _ (biasTSRN_hasDerivAt a αL ha hαL) (biasTSRN_zero a αL ha hαL)
      (bTSphi_pos _ αL hφ0 hφ1 hαL.1 hαL.2)⟩

lemma compare_lt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hΨ : 0 < combinedBias a αL) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a αL ε| < |biasTSRN a αL ε| := by
  obtain ⟨e1, e2⟩ := signs_eventually a αL ha hαL
  have e3 := eventually_pos_of_deriv _ _ (sum_bias_hasDerivAt a αL ha hαL)
    (by simp [biasDD_zero a αL ha hαL, biasTSRN_zero a αL ha hαL]) hΨ
  apply exists_delta_of_eventually
  filter_upwards [e1, e2, e3] with ε h1 h2 h3
  rw [abs_of_neg h1, abs_of_pos h2]
  linarith

lemma compare_gt (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (hΨ : combinedBias a αL < 0) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasTSRN a αL ε| < |biasDD a αL ε| := by
  obtain ⟨e1, e2⟩ := signs_eventually a αL ha hαL
  have e3 := eventually_neg_of_deriv _ _ (sum_bias_hasDerivAt a αL ha hαL)
    (by simp [biasDD_zero a αL ha hαL, biasTSRN_zero a αL ha hαL]) hΨ
  apply exists_delta_of_eventually
  filter_upwards [e1, e2, e3] with ε h1 h2 h3
  rw [abs_of_neg h1, abs_of_pos h2]
  linarith

theorem theorem_4_proof (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    0 < thresholdA αL ∧
    combinedBias (thresholdA αL) αL = 0 ∧
    (∀ a : ℝ, 0 < a → combinedBias a αL = 0 → a = thresholdA αL) ∧
    (∀ a : ℝ, 0 < a → a < thresholdA αL →
      0 < combinedBias a αL ∧
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a αL ε| < |biasTSRN a αL ε|) ∧
    (∀ a : ℝ, thresholdA αL < a →
      combinedBias a αL < 0 ∧
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasTSRN a αL ε| < |biasDD a αL ε|) ∧
    thresholdA αL =
      (4 * (2 * αL ^ 2 - 8 * αL + 7) + 4 * Real.sqrt (8 * αL ^ 2 - 24 * αL + 17)) /
        (2 * (αL - 2) * (αL - 4)) := by
  obtain ⟨hs0, -⟩ := aStar_spec αL hαL.1 hαL.2
  rw [thresholdA_eq αL hαL]
  refine ⟨hs0, (combinedBias_zero_iff _ αL hs0 hαL).2 rfl,
    fun a ha h => (combinedBias_zero_iff a αL ha hαL).1 h, ?_, ?_, ?_⟩
  · intro a ha hlt
    have hΨ := (combinedBias_pos_iff a αL ha hαL).1.2 hlt
    exact ⟨hΨ, compare_lt a αL ha hαL hΨ⟩
  · intro a hlt
    have ha : 0 < a := hs0.trans hlt
    have hΨ := (combinedBias_pos_iff a αL ha hαL).2.2 hlt
    exact ⟨hΨ, compare_gt a αL ha hαL hΨ⟩
  · exact aStar_eq_closed αL hαL.1 hαL.2

/-! ## Part 7: derivative of the threshold, Theorem 5 -/

lemma aClosed_hasDerivAt (αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) :
    HasDerivAt aClosed
      (16 * ((-4 * αL ^ 3 + 18 * αL ^ 2 - 21 * αL + 3) - rr αL * (2 * αL ^ 2 - 9 * αL + 11)) /
        (rr αL * (2 * (αL - 2) * (αL - 4)) ^ 2)) αL := by
  obtain ⟨hr0, hr2, hr3, hr4, hr5⟩ := rr_facts αL h0 h1
  have hq : (8 * αL ^ 2 - 24 * αL + 17) ≠ 0 := by nlinarith
  have hq' : HasDerivAt (fun x : ℝ => 8 * x ^ 2 - 24 * x + 17) (16 * αL - 24) αL := by
    have := ((hasDerivAt_pow 2 αL).const_mul 8).sub ((hasDerivAt_id αL).const_mul 24)
    exact (this.add_const 17).congr_deriv (by norm_num; ring)
  have hs := hq'.sqrt hq
  have hN : HasDerivAt (fun x : ℝ => 4 * (2 * x ^ 2 - 8 * x + 7) +
      4 * Real.sqrt (8 * x ^ 2 - 24 * x + 17))
      (4 * (4 * αL - 8) + 4 * ((16 * αL - 24) / (2 * Real.sqrt (8 * αL ^ 2 - 24 * αL + 17))))
      αL := by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 8 * x + 7) (4 * αL - 8) αL := by
      have := ((hasDerivAt_pow 2 αL).const_mul 2).sub ((hasDerivAt_id αL).const_mul 8)
      exact (this.add_const 7).congr_deriv (by norm_num; ring)
    exact (h2.const_mul 4).add (hs.const_mul 4)
  have hM : HasDerivAt (fun x : ℝ => 2 * (x - 2) * (x - 4)) (4 * αL - 12) αL := by
    have := (((hasDerivAt_id αL).sub_const 2).const_mul 2).mul ((hasDerivAt_id αL).sub_const 4)
    exact this.congr_deriv (by simp; ring)
  have hMne : 2 * (αL - 2) * (αL - 4) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  have h := hN.div hM hMne
  refine h.congr_deriv ?_
  change _ = 16 * ((-4 * αL ^ 3 + 18 * αL ^ 2 - 21 * αL + 3) -
    Real.sqrt (8 * αL ^ 2 - 24 * αL + 17) * (2 * αL ^ 2 - 9 * αL + 11)) /
      (Real.sqrt (8 * αL ^ 2 - 24 * αL + 17) * (2 * (αL - 2) * (αL - 4)) ^ 2)
  have hr2' : Real.sqrt (8 * αL ^ 2 - 24 * αL + 17) ^ 2 = 8 * αL ^ 2 - 24 * αL + 17 := hr2
  have hr0' : Real.sqrt (8 * αL ^ 2 - 24 * αL + 17) ≠ 0 := hr0.ne'
  set r := Real.sqrt (8 * αL ^ 2 - 24 * αL + 17)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination (3072 - 5632 * αL + 4032 * αL ^ 2 - 1408 * αL ^ 3 + 240 * αL ^ 4 -
    16 * αL ^ 5) * hr2'


lemma aClosed_deriv_neg (αL : ℝ) (h0 : 0 < αL) (h1 : αL < 1) :
    16 * ((-4 * αL ^ 3 + 18 * αL ^ 2 - 21 * αL + 3) - rr αL * (2 * αL ^ 2 - 9 * αL + 11)) /
        (rr αL * (2 * (αL - 2) * (αL - 4)) ^ 2) < 0 := by
  obtain ⟨hr0, hr2, hr3, hr4, hr5⟩ := rr_facts αL h0 h1
  have hK : 0 < 2 * αL ^ 2 - 9 * αL + 11 := by nlinarith
  have hS : (-4 * αL ^ 3 + 18 * αL ^ 2 - 21 * αL + 3) ^ 2 <
      (rr αL * (2 * αL ^ 2 - 9 * αL + 11)) ^ 2 := by
    have e : (rr αL * (2 * αL ^ 2 - 9 * αL + 11)) ^ 2 -
        (-4 * αL ^ 3 + 18 * αL ^ 2 - 21 * αL + 3) ^ 2 =
        16 * (αL - 4) ^ 2 * (2 - αL) ^ 3 * (1 - αL) := by
      rw [mul_pow, hr2]; ring
    have : 0 < 16 * (αL - 4) ^ 2 * (2 - αL) ^ 3 * (1 - αL) := by
      apply mul_pos (mul_pos (mul_pos (by norm_num) (by nlinarith)) (by
        apply pow_pos; linarith)) (by linarith)
    linarith
  have hlt := abs_lt_of_sq_lt_sq hS (by positivity)
  have hP := le_abs_self (-4 * αL ^ 3 + 18 * αL ^ 2 - 21 * αL + 3)
  have hMne : 2 * (αL - 2) * (αL - 4) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  apply div_neg_of_neg_of_pos
  · linarith
  · positivity

lemma thresholdA_hasDerivAt (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt thresholdA d αL := by
  refine ⟨_, aClosed_deriv_neg αL hαL.1 hαL.2, ?_⟩
  have hev : thresholdA =ᶠ[𝓝 αL] aClosed := by
    filter_upwards [Ioo_mem_nhds hαL.1 hαL.2] with x hx
    rw [thresholdA_eq x hx, aStar_eq_closed x hx.1 hx.2]
  exact (aClosed_hasDerivAt αL hαL.1 hαL.2).congr_of_eventuallyEq hev

theorem theorem_5_proof :
    (∀ αL ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, d < 0 ∧ HasDerivAt thresholdA d αL) ∧
    StrictAntiOn thresholdA (Set.Ioo 0 1) := by
  refine ⟨thresholdA_hasDerivAt, ?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro x hx
    obtain ⟨d, -, hd⟩ := thresholdA_hasDerivAt x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    obtain ⟨d, hdn, hd⟩ := thresholdA_hasDerivAt x hx
    rw [hd.deriv]; exact hdn

lemma thresholdA_half : thresholdA (1 / 2) = 4 / 3 + 8 * Real.sqrt 7 / 21 := by
  have h : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  rw [(theorem_4_proof (1 / 2) h).2.2.2.2.2]
  norm_num
  ring

lemma two_lt_thresholdA_half : 2 < thresholdA (1 / 2) := by
  rw [thresholdA_half]
  have : (7 / 4 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

lemma isBiasThreshold_thresholdA (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    IsBiasThreshold αL (thresholdA αL) := by
  obtain ⟨-, -, -, h4, h5, -⟩ := theorem_4_proof αL hαL
  intro a ha
  exact ⟨fun h => (h4 a ha h).2, fun h => (h5 a h).2⟩

lemma not_both (P Q : ℝ → Prop) (hPQ : ∀ ε, P ε → Q ε → False)
    (hP : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, P ε) (hQ : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, Q ε) : False := by
  obtain ⟨δ1, h1, hP⟩ := hP
  obtain ⟨δ2, h2, hQ⟩ := hQ
  have hm : 0 < min δ1 δ2 := lt_min h1 h2
  have hε : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ1 := ⟨by positivity, by
    have := min_le_left δ1 δ2; linarith⟩
  have hε' : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ2 := ⟨by positivity, by
    have := min_le_right δ1 δ2; linarith⟩
  exact hPQ _ (hP _ hε) (hQ _ hε')

lemma isBiasThreshold_unique (αL b : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) (hb : 0 < b)
    (h : IsBiasThreshold αL b) : b = thresholdA αL := by
  have ht := isBiasThreshold_thresholdA αL hαL
  have ht0 := (theorem_4_proof αL hαL).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm0 : 0 < (b + thresholdA αL) / 2 := by positivity
    have hA := (h _ hm0).2 (by linarith)
    have hB := (ht _ hm0).1 (by linarith)
    obtain ⟨δ1, h1, hA⟩ := hA
    obtain ⟨δ2, h2, hB⟩ := hB
    have hε : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ1 := ⟨by positivity, by
      have := min_le_left δ1 δ2; linarith⟩
    have hε' : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ2 := ⟨by positivity, by
      have := min_le_right δ1 δ2; linarith⟩
    have := hA _ hε
    have := hB _ hε'
    linarith
  · have hm0 : 0 < (b + thresholdA αL) / 2 := by positivity
    have hA := (h _ hm0).1 (by linarith)
    have hB := (ht _ hm0).2 (by linarith)
    obtain ⟨δ1, h1, hA⟩ := hA
    obtain ⟨δ2, h2, hB⟩ := hB
    have hε : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ1 := ⟨by positivity, by
      have := min_le_left δ1 δ2; linarith⟩
    have hε' : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ2 := ⟨by positivity, by
      have := min_le_right δ1 δ2; linarith⟩
    have := hA _ hε
    have := hB _ hε'
    linarith

theorem theorem_1_proof :
    (∀ a αL : ℝ, 0 < a → αL ∈ Set.Ioo (0 : ℝ) 1 →
      (∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, biasDD a αL ε < 0) ∧
      (∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < biasTSRN a αL ε)) ∧
    (∀ αL ∈ Set.Ioo (0 : ℝ) 1,
      0 < thresholdA αL ∧ IsBiasThreshold αL (thresholdA αL) ∧
      ∀ b : ℝ, 0 < b → IsBiasThreshold αL b → b = thresholdA αL) ∧
    thresholdA (1 / 2) = 4 / 3 + 8 * Real.sqrt 7 / 21 ∧
    (∀ a : ℝ, 0 < a → a ≤ 2 →
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a (1 / 2) ε| < |biasTSRN a (1 / 2) ε|) ∧
    (∀ αL ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, d < 0 ∧ HasDerivAt thresholdA d αL) := by
  refine ⟨?_, ?_, thresholdA_half, ?_, thresholdA_hasDerivAt⟩
  · intro a αL ha hαL
    obtain ⟨e1, e2⟩ := signs_eventually a αL ha hαL
    exact ⟨exists_delta_of_eventually _ e1, exists_delta_of_eventually _ e2⟩
  · intro αL hαL
    exact ⟨(theorem_4_proof αL hαL).1, isBiasThreshold_thresholdA αL hαL,
      fun b hb h => isBiasThreshold_unique αL b hαL hb h⟩
  · intro a ha h2
    have h : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    exact ((theorem_4_proof (1 / 2) h).2.2.2.1 a ha
      (lt_of_le_of_lt h2 two_lt_thresholdA_half)).2

theorem corollary_1_proof :
    thresholdA (1 / 2) = 4 / 3 + 8 * Real.sqrt 7 / 21 ∧
    ∀ a : ℝ, 0 < a → a ≠ thresholdA (1 / 2) →
      ((∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a (1 / 2) ε| < |biasTSRN a (1 / 2) ε|) ↔
        a < thresholdA (1 / 2)) := by
  have h : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨-, -, -, h4, h5, -⟩ := theorem_4_proof (1 / 2) h
  refine ⟨thresholdA_half, fun a ha hne => ⟨fun hex => ?_, fun hlt => (h4 a ha hlt).2⟩⟩
  by_contra hc
  have hgt : thresholdA (1 / 2) < a := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm hne)
  obtain ⟨δ1, h1, hA⟩ := hex
  obtain ⟨δ2, h2, hB⟩ := (h5 a hgt).2
  have hε : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ1 := ⟨by positivity, by
    have := min_le_left δ1 δ2; linarith⟩
  have hε' : min δ1 δ2 / 2 ∈ Set.Ioo 0 δ2 := ⟨by positivity, by
    have := min_le_right δ1 δ2; linarith⟩
  have := hA _ hε
  have := hB _ hε'
  linarith

/-! ## Lemma 6: boundary behaviour of Ψ -/

noncomputable def PsiPhi (φ αL : ℝ) : ℝ := (1 - φ) * gq φ αL / (2 * (2 - αL) * (2 - φ))

lemma PsiPhi_continuousAt (φ αL : ℝ) (hφ : φ ≠ 2) (hα : αL ≠ 2) :
    ContinuousAt (fun x => PsiPhi x αL) φ := by
  unfold PsiPhi gq
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  apply mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 (Ne.symm hα)))
    (sub_ne_zero.2 (Ne.symm hφ))

lemma hatSC_tendsto_zero : Tendsto hatSC (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun a : ℝ => (-a + Real.sqrt (a ^ 2 + 4 * a * 1)) / (2 * 1)) 0 := by
    fun_prop
  have ht : Tendsto (fun a : ℝ => (-a + Real.sqrt (a ^ 2 + 4 * a * 1)) / (2 * 1)) (𝓝 0) (𝓝 0) := by
    have := hc.tendsto; simpa using this
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [hatSC_eq a ha]; rfl

lemma hatSC_tendsto_one : Tendsto hatSC atTop (𝓝 1) := by
  have hlow : Tendsto (fun a : ℝ => 1 - 1 / a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun a : ℝ => (1:ℝ) / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with a ha
    obtain ⟨h0, h1, h2⟩ := hatSC_spec a ha
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ha]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with a ha
    exact (hatSC_spec a ha).2.1.le

theorem lemma_6_proof (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun a => combinedBias a αL) (𝓝[>] 0) (𝓝 ((αL - 1) / (αL - 2))) ∧
    0 < (αL - 1) / (αL - 2) ∧
    Tendsto (fun a => combinedBias a αL) atTop (𝓝[<] 0) ∧
    (∃ η > 0, ∀ a ∈ Set.Ioo 0 η, 0 < combinedBias a αL) ∧
    (∃ A : ℝ, ∀ a ≥ A, combinedBias a αL < 0) := by
  obtain ⟨hα0, hα1⟩ := hαL
  obtain ⟨hs0, -⟩ := aStar_spec αL hα0 hα1
  have hα2 : αL ≠ 2 := by intro h; linarith
  refine ⟨?_, div_pos_of_neg_of_neg (by linarith) (by linarith), ?_, ?_, ?_⟩
  · have hc := (PsiPhi_continuousAt 0 αL (by norm_num) hα2).tendsto.comp hatSC_tendsto_zero
    have hv : PsiPhi 0 αL = (αL - 1) / (αL - 2) := by
      unfold PsiPhi gq
      have : 2 - αL ≠ 0 := by intro h; linarith
      have : αL - 2 ≠ 0 := by intro h; linarith
      field_simp
      ring
    rw [hv] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (combinedBias_eq a αL ha ⟨hα0, hα1⟩).symm
  · rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc := (PsiPhi_continuousAt 1 αL (by norm_num) hα2).tendsto.comp hatSC_tendsto_one
      have hv : PsiPhi 1 αL = 0 := by unfold PsiPhi; simp
      rw [hv] at hc
      refine hc.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      exact (combinedBias_eq a αL ha ⟨hα0, hα1⟩).symm
    · filter_upwards [eventually_gt_atTop (aStar αL)] with a ha
      exact (combinedBias_pos_iff a αL (hs0.trans ha) ⟨hα0, hα1⟩).2.2 ha
  · exact ⟨aStar αL, hs0, fun a ha => (combinedBias_pos_iff a αL ha.1 ⟨hα0, hα1⟩).1.2 ha.2⟩
  · refine ⟨aStar αL + 1, fun a ha => ?_⟩
    have ha' : aStar αL < a := by linarith
    exact (combinedBias_pos_iff a αL (hs0.trans ha') ⟨hα0, hα1⟩).2.2 ha'

end DoubleDiagonal



namespace DoubleDiagonal

open Filter Topology

/-! ## Milestones: Lemmas 3, 4, 5, 7, 8, 9 and Corollary 2 -/

lemma sqrt_split (a k : ℝ) (ha : 0 < a) :
    Real.sqrt (a ^ 2 + 4 * a * k) = Real.sqrt a * Real.sqrt (a + 4 * k) := by
  rw [← Real.sqrt_mul ha.le]
  congr 1; ring

theorem lemma_3_proof (a : ℝ) (ha : 0 < a) :
    1 - hatSC a = hatSC a / (a + hatSC a) ∧
    (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 = (-a + Real.sqrt a * Real.sqrt (a + 4)) / 2 ∧
    0 < (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 ∧
    1 - (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 =
      (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 / (a + (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2) ∧
    (∀ s : ℝ, 0 < s → 1 - s = s / (a + s) → s = (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2) ∧
    hatSC a = (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 := by
  have hg : gss a 1 = (-a + Real.sqrt (a ^ 2 + 4 * a)) / 2 := by simp [gss]
  have hS := hatSC_eq a ha
  have hiff := fun s => isGlobal_iff a 1 s ha one_pos
  have hsp := gss_spec a 1 ha one_pos
  have hglob : IsGlobalSteadyState a 1 (gss a 1) := (hiff _).2 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hglob.2.2; rw [hS]; simpa using this
  · have := sqrt_split a 1 ha; simp only [mul_one] at this; rw [this]
  · rw [← hg]; exact hsp.1
  · rw [← hg]; have := hglob.2.2; simpa using this
  · intro s hs h
    rw [← hg]
    apply (hiff s).1
    refine ⟨hs.le, ?_, by simpa using h⟩
    have hd : 0 < a + s := by positivity
    have : s / (a + s) < 1 := (div_lt_one hd).2 (by linarith)
    have : 0 < 1 - s := by rw [h]; positivity
    linarith
  · rw [hS, hg]

theorem lemma_4_proof (a ε : ℝ) (ha : 0 < a) (hε : 0 ≤ ε) :
    1 - hatST a ε = (1 + ε) * hatST a ε / (a + (1 + ε) * hatST a ε) ∧
    (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) =
      (-a + Real.sqrt a * Real.sqrt (a + 4 * (1 + ε))) / (2 * (1 + ε)) ∧
    0 < (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) ∧
    1 - (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) =
      (1 + ε) * ((-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε))) /
        (a + (1 + ε) * ((-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)))) ∧
    (∀ s : ℝ, 0 < s → 1 - s = (1 + ε) * s / (a + (1 + ε) * s) →
      s = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε))) ∧
    hatST a ε = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) := by
  have hk : 0 < 1 + ε := by linarith
  have hg : gss a (1 + ε) = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) := rfl
  have hS := hatST_eq a ε ha hk
  have hiff := fun s => isGlobal_iff a (1 + ε) s ha hk
  have hsp := gss_spec a (1 + ε) ha hk
  have hglob : IsGlobalSteadyState a (1 + ε) (gss a (1 + ε)) := (hiff _).2 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]; exact hglob.2.2
  · rw [sqrt_split a (1 + ε) ha]
  · rw [← hg]; exact hsp.1
  · rw [← hg]; exact hglob.2.2
  · intro s hs h
    rw [← hg]
    apply (hiff s).1
    refine ⟨hs.le, ?_, h⟩
    have hd : 0 < a + (1 + ε) * s := by positivity
    have : 0 < 1 - s := by rw [h]; positivity
    linarith
  · rw [hS, hg]

theorem lemma_5_proof (a : ℝ) (ha : 0 < a) :
    HasDerivWithinAt (fun ε => gteEps a ε)
      (4 * a ^ ((3 : ℝ) / 2) /
        (Real.sqrt (a + 4) * (Real.sqrt a * Real.sqrt (a + 4) + a) ^ 2)) (Set.Ici 0) 0 ∧
    0 < 4 * a ^ ((3 : ℝ) / 2) /
        (Real.sqrt (a + 4) * (Real.sqrt a * Real.sqrt (a + 4) + a) ^ 2) := by
  have hpow : a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt ha.le
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ a + 4 by linarith)
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have ht0 : 0 < Real.sqrt (a + 4) := Real.sqrt_pos.2 (by linarith)
  have hval : hatSC a ^ 2 / (2 * hatSC a + a) = 4 * a ^ ((3 : ℝ) / 2) /
      (Real.sqrt (a + 4) * (Real.sqrt a * Real.sqrt (a + 4) + a) ^ 2) := by
    rw [hpow, (lemma_3_proof a ha).2.2.2.2.2, (lemma_3_proof a ha).2.1]
    set s := Real.sqrt a
    set t := Real.sqrt (a + 4)
    have hst : s < t := by nlinarith
    have e1 : 2 * ((-a + s * t) / 2) + a = s * t := by ring
    rw [e1, div_eq_div_iff (by positivity) (by positivity)]
    rw [← hs]
    have : t ^ 2 = s ^ 2 + 4 := by rw [ht, hs]
    linear_combination (s ^ 4 * t * (t ^ 2 - s ^ 2 + 4) / 4) * this
  refine ⟨?_, ?_⟩
  · rw [← hval]; exact (gteEps_hasDerivAt a ha).hasDerivWithinAt
  · rw [hpow]; positivity


theorem lemma_7_proof (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    let D := (a + Real.sqrt (a ^ 2 + 4 * a)) / 2
    let N := D + 1
    let φ := D / N
    D = (a + Real.sqrt a * Real.sqrt (a + 4)) / 2 ∧
    N = (a + 2 + Real.sqrt a * Real.sqrt (a + 4)) / 2 ∧
    IsExpSteadyState a αL 0 ((1 - αL) * φ) (αL * φ) ∧
    (∀ sC sT : ℝ, IsExpSteadyState a αL 0 sC sT → sC = (1 - αL) * φ ∧ sT = αL * φ) ∧
    φ = hatSC a ∧
    denomTreated a 0 ((1 - αL) * φ) (αL * φ) = a + φ ∧
    denomControl a ((1 - αL) * φ) (αL * φ) = a + φ := by
  intro D N φ
  have hsq : Real.sqrt (a ^ 2 + 4 * a) = Real.sqrt a * Real.sqrt (a + 4) := by
    have := sqrt_split a 1 ha; simp only [mul_one] at this; exact this
  have hS := (lemma_3_proof a ha).2.2.2.2.2
  obtain ⟨hφ0, hφ1, hφ2⟩ := hatSC_spec a ha
  have hD : D = a + hatSC a := by simp only [D]; rw [hS]; ring
  have hφ : φ = hatSC a := by
    simp only [φ, N]
    rw [hD, div_eq_iff (by positivity)]
    nlinarith
  refine ⟨by simp only [D]; rw [hsq], by simp only [N, D]; rw [hsq]; ring, ?_, ?_, hφ, ?_, ?_⟩
  · rw [hφ]; exact expSS_zero a αL ha hαL
  · intro sC sT h
    rw [hφ]
    exact expSS_unique a αL 0 _ _ sC sT ha hαL (by norm_num) (expSS_zero a αL ha hαL) h
  · unfold denomTreated; ring
  · unfold denomControl; ring

theorem lemma_9_proof (a αL sC sT : ℝ) (ha : 0 < a) (hsC : 0 ≤ sC) (hsT : 0 ≤ sT) :
    let D := a + sC + sT
    HasDerivAt (fun ε => F1 a αL ε sC sT) (sC * sT / (2 * D ^ 2)) 0 ∧
    HasDerivAt (fun ε => F2 a αL ε sC sT) (-(sT * (a + sC)) / (2 * D ^ 2)) 0 := by
  intro D
  have hD1 : a + sC + (1 + 0) * sT ≠ 0 := by simp only [add_zero, one_mul]; positivity
  have h1 := F1_d_eps a αL 0 sC sT hD1
  have h2 := F2_d_eps a αL 0 sC sT hD1
  simp only [zero_add, add_zero, one_mul] at h1 h2
  exact ⟨h1, h2⟩

theorem lemma_8_proof (a αL sC sT : ℝ) (ha : 0 < a) (hsC : 0 ≤ sC) (hsT : 0 ≤ sT) :
    let D := a + sC + sT
    let A11 := -1 - (a + sT) / D ^ 2
    let A12 := sC / D ^ 2
    let A21 := sT / D ^ 2
    let A22 := -1 - (a + sC) / D ^ 2
    HasFDerivAt (fun p : ℝ × ℝ => (F1 a αL 0 p.1 p.2, F2 a αL 0 p.1 p.2))
      ((A11 • ContinuousLinearMap.fst ℝ ℝ ℝ + A12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (A21 • ContinuousLinearMap.fst ℝ ℝ ℝ + A22 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (sC, sT) ∧
    A11 * A22 - A12 * A21 = 1 + (a + D) / D ^ 2 + a / D ^ 3 ∧
    0 < 1 + (a + D) / D ^ 2 + a / D ^ 3 := by
  intro D A11 A12 A21 A22
  have hD : 0 < D := by positivity
  have hD1 : a + sC + (1 + 0) * sT ≠ 0 := by simp only [add_zero, one_mul]; exact hD.ne'
  have hD2 : a + sC + sT ≠ 0 := hD.ne'
  have hc := Fm_contDiffAt a αL ((0:ℝ), sC, sT) hD1 hD2
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => (F1 a αL 0 p.1 p.2, F2 a αL 0 p.1 p.2))
      (sC, sT) := by
    have h := (hc.differentiableAt one_ne_zero).comp (sC, sT)
      ((differentiableAt_const (0:ℝ)).prodMk differentiableAt_id)
    exact h
  have hd1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => F1 a αL 0 p.1 p.2) (sC, sT) := hdiff.fst
  have hd2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => F2 a αL 0 p.1 p.2) (sC, sT) := hdiff.snd
  have h1 := hasFDerivAt_of_partials2 _ (sC, sT) _ _ hd1
    (F1_d_x a αL 0 sC sT hD1 hD2) (F1_d_y a αL 0 sC sT hD1 hD2)
  have h2 := hasFDerivAt_of_partials2 _ (sC, sT) _ _ hd2
    (F2_d_x a αL 0 sC sT hD1 hD2) (F2_d_y a αL 0 sC sT hD1 hD2)
  refine ⟨?_, ?_, by positivity⟩
  · refine (h1.prodMk h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hD' : a + sC + sT ≠ 0 := hD.ne'
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, A11, A12, A21, A22, D]
    ext <;> simp only [add_zero, one_mul, mul_one] <;> field_simp <;> ring
  · simp only [A11, A12, A21, A22]
    have hDe : D = a + sC + sT := rfl
    field_simp
    rw [hDe]; ring

theorem corollary_2_proof (a αL : ℝ) (ha : 0 < a) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    let sC := expSC a αL 0
    let sT := expST a αL 0
    let D := a + sC + sT
    let A11 := -1 - (a + sT) / D ^ 2
    let A12 := sC / D ^ 2
    let A21 := sT / D ^ 2
    let A22 := -1 - (a + sC) / D ^ 2
    let B1 := sC * sT / (2 * D ^ 2)
    let B2 := -(sT * (a + sC)) / (2 * D ^ 2)
    let detJ := A11 * A22 - A12 * A21
    HasDerivWithinAt (fun ε => expSC a αL ε) ((-B1 * A22 + B2 * A12) / detJ) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun ε => expST a αL ε) ((-B2 * A11 + B1 * A21) / detJ) (Set.Ici 0) 0 := by
  intro sC sT D A11 A12 A21 A22 B1 B2 detJ
  obtain ⟨h1, h2, -⟩ := expSS_hasDerivAt a αL ha hαL
  obtain ⟨hX0, hY0⟩ := expSC_zero a αL ha hαL
  have e1 : sC = (1 - αL) * hatSC a := hX0
  have e2 : sT = αL * hatSC a := hY0
  simp only [detJ, A11, A12, A21, A22, B1, B2, D, e1, e2]
  exact ⟨h1.hasDerivWithinAt, h2.hasDerivWithinAt⟩

end DoubleDiagonal


open DoubleDiagonal


theorem solution (a ε : ℝ) (ha : 0 < a) (hε : 0 ≤ ε) :
    1 - hatST a ε = (1 + ε) * hatST a ε / (a + (1 + ε) * hatST a ε) ∧
    (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) =
      (-a + Real.sqrt a * Real.sqrt (a + 4 * (1 + ε))) / (2 * (1 + ε)) ∧
    0 < (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) ∧
    1 - (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) =
      (1 + ε) * ((-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε))) /
        (a + (1 + ε) * ((-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)))) ∧
    (∀ s : ℝ, 0 < s → 1 - s = (1 + ε) * s / (a + (1 + ε) * s) →
      s = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε))) ∧
    hatST a ε = (-a + Real.sqrt (a ^ 2 + 4 * a * (1 + ε))) / (2 * (1 + ε)) :=
  lemma_4_proof a ε ha hε
