-- Prove2me | solution 1 for DivQuotient.coherent_of_portfolioConvex
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:23:54.408194+00:00
-- url     : https://prove2.me/submissions/99beaa0d-13d3-4fe1-b23d-fd5e1e2b13eb

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects
import Definitions.hex_cb.hex_0e.Def_DivQuotient_DQ

open MeasureTheory Filter Topology DivQuotient

private theorem const_mono' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (h : a ≤ b) : Lp.const ⊤ P a ≤ Lp.const ⊤ P b := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_const (p := ⊤) (μ := P) (c := a),
    Lp.coeFn_const (p := ⊤) (μ := P) (c := b)] with x ha hb
  simpa only [ha, hb, Function.const_apply] using h

private theorem gap_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Lp ℝ ⊤ P} {c : ℝ} (hc : 0 ≤ c)
    (h : A - Lp.const ⊤ P c ≤ B) : ‖Lp.posPart (A - B)‖ ≤ c := by
  have hle : A - B ≤ Lp.const ⊤ P c := by
    rw [sub_le_iff_le_add] at h ⊢
    rwa [add_comm]
  have bound : ∀ᵐ x ∂P, ‖Lp.posPart (A - B) x‖ ≤ c := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hle, Lp.coeFn_const (p := ⊤) (μ := P) (c := c),
      Lp.coeFn_posPart (A - B)] with x hx hcx hp
    rw [hp, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le _ hc
    simpa only [hcx, Function.const_apply] using hx
  simpa using Lp.norm_le_of_ae_bound hc bound

private theorem Rlim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) (X : Fin n → Lp ℝ ⊤ P) :
    Tendsto (fun c : ℝ => Rmap φ D (S (phiCenter φ X) - Lp.const ⊤ P c)) (𝓝[>] 0)
      (𝓝 (Rmap φ D (S (phiCenter φ X)))) := by
  classical
  let A := S (phiCenter φ X)
  have monoR : Monotone (Rmap φ D) := fun _ _ h =>
    le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  have hDX (W : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ W) = D W := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI W (fun i => -φ (W i))
  have hc (Z : Lp ℝ ⊤ P) : φ (Z - Lp.const ⊤ P (φ Z)) = 0 := by
    simpa [sub_eq_add_neg] using hφ.2.1 Z (-φ Z)
  have hA : Rmap φ D A ≤ D X := by unfold Rmap; apply iInf₂_le X; exact le_rfl
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨b, hdb, hb⟩ := exists_between hd
    let u (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hu (k : ℕ) : 0 < u k := by dsimp [u]; positivity
    have step : ∃ k, d < Rmap φ D (A - Lp.const ⊤ P (u k)) := by
      by_contra! hn
      have witnesses (k : ℕ) : ∃ W, A - Lp.const ⊤ P (u k) ≤ S (phiCenter φ W) ∧ D W < b := by
        have h := (hn k).trans_lt hdb
        unfold Rmap at h
        obtain ⟨W, hw⟩ := iInf_lt_iff.mp h
        obtain ⟨hW, hbW⟩ := iInf_lt_iff.mp hw
        exact ⟨W, hW, hbW⟩
      choose W hW hw using witnesses
      have hlim : Tendsto (fun k => ‖Lp.posPart (A - S (phiCenter φ (W k)))‖)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun k => gap_bound (hu k).le (hW k))
          tendsto_one_div_add_atTop_nhds_zero_nat
      have he := hC (fun k => phiCenter φ (W k)) (phiCenter φ X)
        (fun k i => (hc _).trans (hc _).symm) hlim b (by rw [hDX]; exact hb.trans_le hA)
      obtain ⟨k, hk⟩ := he.exists
      exact (hw k).not_ge (hk.le.trans_eq (hDX _))
    obtain ⟨k, hk⟩ := step
    filter_upwards [(gt_mem_nhds (hu k)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with c hc'
    exact hk.trans_le (monoR (sub_le_sub_left (const_mono' (le_of_lt (show c < u k from hc'))) A))
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with c hc'
    have hz : 0 ≤ Lp.const ⊤ P c := by
      simpa using (const_mono' (P := P) (le_of_lt (show 0 < c from hc')))
    exact (monoR (sub_le_self A hz)).trans_lt hd

private theorem Rcenter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ X Y : Fin n → Lp ℝ ⊤ P, S (phiCenter φ X) = S (phiCenter φ Y) → D X = D Y) ∧
      ∀ X : Fin n → Lp ℝ ⊤ P, Rmap φ D (S (phiCenter φ X)) = D X := by
  have hc (Z : Lp ℝ ⊤ P) : φ (Z - Lp.const ⊤ P (φ Z)) = 0 := by
    simpa [sub_eq_add_neg] using hφ.2.1 Z (-φ Z)
  have hD (X : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ X) = D X := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI X (fun i => -φ (X i))
  have cmp (X Y : Fin n → Lp ℝ ⊤ P) (h : S (phiCenter φ X) ≤ S (phiCenter φ Y)) : D X ≤ D Y := by
    rw [← hD X, ← hD Y]
    exact hR _ _ (fun i => (hc _).trans (hc _).symm) h
  refine ⟨fun X Y h => le_antisymm (cmp X Y h.le) (cmp Y X h.ge), ?_⟩
  intro X
  unfold Rmap
  exact le_antisymm (by apply iInf₂_le X; exact le_rfl) (le_iInf₂ (fun Y h => cmp X Y h))

private theorem Rprops {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ (l : ℝ) (X : Lp ℝ ⊤ P), 0 < l → Rmap φ D (l • X) = Rmap φ D X) ∧
      (∀ X Y : Lp ℝ ⊤ P, X ≤ Y → Rmap φ D X ≤ Rmap φ D Y) ∧
      Rmap φ D 0 = 0 := by
  have zeroφ : φ 0 = 0 := by
    have h := hφ.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have scale (l : ℝ) (hl : 0 < l) (W : Fin n → Lp ℝ ⊤ P) :
      S (phiCenter φ (l • W)) = l • S (phiCenter φ W) := by
    unfold S
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phiCenter, Pi.smul_apply, hφ.2.2 l _ hl, smul_sub]
    rfl
  have shrink (l : ℝ) (hl : 0 < l) (X : Lp ℝ ⊤ P) :
      Rmap φ D (l • X) ≤ Rmap φ D X := by
    unfold Rmap
    refine le_iInf₂ fun W h => ?_
    have h' : l • X ≤ S (phiCenter φ (l • W)) := by
      rw [scale l hl]
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [(Lp.coeFn_le _ _).mpr h, Lp.coeFn_smul l X,
        Lp.coeFn_smul l (S (phiCenter φ W))] with x hx h1 h2
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hx hl.le
    exact (iInf₂_le (l • W) h').trans_eq (hSI l W hl)
  refine ⟨?_, ?_, ?_⟩
  · intro l X hl
    refine le_antisymm (shrink l hl X) ?_
    simpa [smul_smul, ne_of_gt hl] using shrink l⁻¹ (inv_pos.mpr hl) (l • X)
  · intro X Y h
    unfold Rmap
    exact le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  · unfold Rmap
    refine le_antisymm ((iInf₂_le (0 : Fin n → Lp ℝ ⊤ P) ?_).trans_eq hN.1) (le_iInf₂ (fun W _ => hNonneg W))
    simp [S, phiCenter, zeroφ]

private theorem upperCash {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp ℝ ⊤ P) : ∃ m : ℝ, X ≤ Lp.const ⊤ P m := by
  let m := lpNorm X ⊤ P
  refine ⟨m, (Lp.coeFn_le _ _).mp ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp X), Lp.coeFn_const (p := ⊤) (μ := P) (c := m)]
    with x hx hm
  rw [hm]
  exact (le_abs_self _).trans hx

private theorem representation' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ β : ℝ, 0 < β → IsExtMCP (rhoBeta φ D β)) ∧
      (∀ β γ : ℝ, 0 < β → β ≤ γ → ∀ X, rhoBeta φ D γ X ≤ rhoBeta φ D β X) ∧
      ∀ X : Fin n → Lp ℝ ⊤ P,
        D X = ⨅ β ∈ {β : ℝ | 0 < β ∧ rhoBeta φ D β (S X) ≤ ∑ i, (φ (X i) : EReal)},
          (β : EReal) := by
  classical
  obtain ⟨scale, monoR, zeroR⟩ := Rprops φ hφ D hNonneg hLI hSI hR hN hC
  have rc := (Rcenter φ hφ D hNonneg hLI hSI hR hN hC).2
  have admiss (β : ℝ) (X : Lp ℝ ⊤ P) (m : ℝ)
      (hm : Rmap φ D (X - Lp.const ⊤ P m) ≤ β) : rhoBeta φ D β X ≤ (m : EReal) := by
    unfold rhoBeta
    apply iInf₂_le m
    exact hm
  have lower (β : ℝ) (X : Lp ℝ ⊤ P) (a : EReal)
      (ha : ∀ m : ℝ, Rmap φ D (X - Lp.const ⊤ P m) ≤ β → a ≤ (m : EReal)) : a ≤ rhoBeta φ D β X :=
    le_iInf₂ ha
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      obtain ⟨m, hm⟩ := upperCash X
      exact ne_top_of_le_ne_top (EReal.coe_ne_top m) (admiss _ _ m
        ((monoR _ _ (sub_nonpos.mpr hm)).trans (by rw [zeroR]; exact_mod_cast hβ.le)))
    · intro X Y h
      apply lower
      intro m hm
      exact admiss _ _ _ ((monoR _ _ (sub_le_sub_right h _)).trans hm)
    · intro X c
      apply le_antisymm
      · apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mp
        apply lower
        intro m hm
        apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mpr
        apply admiss _ _ (m+c)
        simpa only [map_add, add_sub_add_right_eq_sub] using hm
      · apply lower
        intro m hm
        apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mp
        apply admiss _ _ (m-c)
        simpa only [map_sub, sub_sub_eq_add_sub] using hm
    · intro l X hl
      have hl' : 0 < (l : EReal) := by exact_mod_cast hl
      have tr (m : ℝ) : Rmap φ D (l • X - Lp.const ⊤ P (l*m)) = Rmap φ D (X - Lp.const ⊤ P m) := by
        convert scale l (X - Lp.const ⊤ P m) hl using 2
        rw [smul_sub]
        rfl
      apply le_antisymm
      · apply (EReal.div_le_iff_le_mul hl' (EReal.coe_ne_top l)).mp
        apply lower
        intro m hm
        apply (EReal.div_le_iff_le_mul hl' (EReal.coe_ne_top l)).mpr
        apply admiss _ _ (l*m)
        rwa [tr]
      · apply lower
        intro m hm
        rw [mul_comm]
        apply (EReal.le_div_iff_mul_le hl' (EReal.coe_ne_top l)).mp
        rw [← EReal.coe_div]
        apply admiss
        rw [← tr (m/l), show l * (m/l) = m by field_simp]
        exact hm
  · intro β γ _ h X
    apply lower
    intro m hm
    exact admiss _ _ _ (hm.trans (by exact_mod_cast h))
  · intro X
    let t : ℝ := ∑ i, φ (X i)
    let A := S (phiCenter φ X)
    have hA : A = S X - Lp.const ⊤ P t := by
      simp [A, S, phiCenter, t, Finset.sum_sub_distrib, map_sum]
    have ht : (t : EReal) = ∑ i, (φ (X i) : EReal) := by
      let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
      exact map_sum f _ _
    have hRC : Rmap φ D A = D X := rc X
    apply le_antisymm
    · refine le_iInf₂ fun β hβ => ?_
      obtain ⟨hp, hr⟩ := hβ
      rw [← ht] at hr
      rw [← hRC]
      apply le_of_tendsto (Rlim φ hφ D hNonneg hLI hSI hR hN hC X)
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hc' : 0 < c := hc
      have hlt : rhoBeta φ D β (S X) < ((t+c : ℝ) : EReal) :=
        hr.trans_lt (by exact_mod_cast lt_add_of_pos_right t hc')
      unfold rhoBeta at hlt
      obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hmem, hmc⟩ := iInf_lt_iff.mp hm
      change Rmap φ D (A - Lp.const ⊤ P c) ≤ (β : EReal)
      apply (monoR _ _ ?_).trans hmem
      rw [hA, sub_sub, ← map_add]
      exact sub_le_sub_left (const_mono' (by exact_mod_cast hmc.le)) _
    · by_contra! bad
      obtain ⟨β, hLo, hHi⟩ := EReal.exists_between_coe_real bad
      have hpos : 0 < β := by exact_mod_cast (hNonneg X).trans_lt hLo
      have hr : rhoBeta φ D β (S X) ≤ ∑ i, (φ (X i) : EReal) := by
        rw [← ht]
        apply admiss
        rw [← hA, hRC]
        exact hLo.le
      exact hHi.not_ge (by apply iInf₂_le β; exact ⟨hpos, hr⟩)

private theorem sandwich' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ ε : ℝ, 0 < ε → ∀ X : Lp ℝ ⊤ P,
        (ε < 1 → (φ X : EReal) ≤ rhoBeta φ D (1 - ε) X) ∧
          rhoBeta φ D (1 + ε) X ≤ (φ X : EReal)) ∧
      (IsSubadditive φ → ∀ β : ℝ, 0 < β → ∀ X : Lp ℝ ⊤ P, (φ X : EReal) ≤ rhoBeta φ D β X) := by
  classical
  have hn : 0 < n := by
    by_contra! hz
    have he : n = 0 := by omega
    subst n
    have h := hN.2.2 0 ⟨0, fun i => Fin.elim0 i, by simp [S]⟩
    rw [hN.1] at h
    exact (not_le_of_gt (show (0 : EReal) < 1 by exact_mod_cast (zero_lt_one : (0 : ℝ) < 1))) h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφ0 : φ 0 = 0 := by
    have h := hφ.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have cash (X : Lp ℝ ⊤ P) (m : ℝ) : φ (X - Lp.const ⊤ P m) = φ X - m := by
    simpa only [sub_eq_add_neg, map_neg] using hφ.2.1 X (-m)
  have centered (Y : Fin n → Lp ℝ ⊤ P) (i : Fin n) : φ (phiCenter φ Y i) = 0 := by
    simp only [phiCenter, cash, sub_self]
  have index (Y : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ Y) = D Y := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI Y (fun i => -φ (Y i))
  have cancel (L : Lp ℝ ⊤ P) : (n : ℝ) • ((n : ℝ)⁻¹ • L) = L := by
    simp [smul_smul, hn'.ne']
  constructor
  · intro ε he X
    constructor
    · intro _
      apply le_iInf₂
      intro m hm
      apply EReal.coe_le_coe_iff.mpr
      by_contra! low
      have hRlt : Rmap φ D (X - Lp.const ⊤ P m) < 1 :=
        (show Rmap φ D _ ≤ ((1-ε : ℝ) : EReal) from hm).trans_lt (by exact_mod_cast (show 1-ε < 1 by linarith))
      unfold Rmap at hRlt
      obtain ⟨Y, hY⟩ := iInf_lt_iff.mp hRlt
      obtain ⟨htot, hDY⟩ := iInf_lt_iff.mp hY
      apply hDY.not_ge
      rw [← index Y]
      apply hN.2.2
      refine ⟨(n : ℝ)⁻¹ • (X - Lp.const ⊤ P m), ?_, ?_⟩
      · intro i
        rw [centered, hφ.2.2 _ _ (inv_pos.mpr hn'), cash]
        exact mul_pos (inv_pos.mpr hn') (sub_pos.mpr low)
      · rwa [cancel]
    · unfold rhoBeta
      apply iInf₂_le (φ X)
      let L := X - Lp.const ⊤ P (φ X)
      let Z := (n : ℝ)⁻¹ • L
      have hz : φ Z = 0 := by
        simp [Z, L, hφ.2.2 _ _ (inv_pos.mpr hn'), cash]
      have hsum : S (phiCenter φ (fun _ : Fin n => Z)) = L := by
        simp only [S, phiCenter, hz, map_zero, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simpa only [Nat.cast_smul_eq_nsmul ℝ] using cancel L
      change Rmap φ D L ≤ ((1+ε : ℝ) : EReal)
      calc
        Rmap φ D L ≤ D (fun _ : Fin n => Z) := by
          unfold Rmap
          apply iInf₂_le (fun _ : Fin n => Z)
          exact hsum.ge
        _ ≤ 1 := hN.2.1 Z
        _ ≤ _ := by exact_mod_cast (show (1 : ℝ) ≤ 1+ε by linarith)
  · intro hsub β _ X
    apply le_iInf₂
    intro m hm
    apply EReal.coe_le_coe_iff.mpr
    have hRlt : Rmap φ D (X - Lp.const ⊤ P m) < ⊤ :=
      (show Rmap φ D _ ≤ (β : EReal) from hm).trans_lt (EReal.coe_lt_top _)
    unfold Rmap at hRlt
    obtain ⟨Y, hY⟩ := iInf_lt_iff.mp hRlt
    obtain ⟨htot, _⟩ := iInf_lt_iff.mp hY
    have hsum (s : Finset (Fin n)) : φ (∑ i ∈ s, phiCenter φ Y i) ≤ 0 := by
      induction s using Finset.induction_on with
      | empty => simp [hφ0]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (hsub _ _).trans (by rw [centered, zero_add]; exact ih)
    have h := (hφ.1 _ _ htot).trans (hsum Finset.univ)
    rwa [cash, sub_nonpos] at h


private theorem hullResult {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ) (hnl : ¬ IsLinear φ) :
    convexHull ℝ (Set.range fun X : Lp ℝ ⊤ P => X - Lp.const ⊤ P (φ X)) = {X | φ X ≤ 0} ∧
      ∃ Y₀ : Lp ℝ ⊤ P, 0 < φ Y₀ + φ (-Y₀) ∧
        ∀ Z : Lp ℝ ⊤ P, φ Z ≤ 0 → ∀ᶠ θ : ℝ in atTop,
          ∃ l ∈ Set.Ico (0 : ℝ) (1 / 2), ∃ X : Lp ℝ ⊤ P,
            Z = (1 - 2 * l) • (X - Lp.const ⊤ P (φ X)) +
                l • (θ • Y₀ - Lp.const ⊤ P (φ (θ • Y₀))) +
                l • (θ • (Lp.const ⊤ P 1 - Y₀) - Lp.const ⊤ P (φ (θ • (Lp.const ⊤ P 1 - Y₀)))) := by
  classical
  let E := Lp ℝ ⊤ P
  let C : ℝ →ₗ[ℝ] E := Lp.constₗ ⊤ P ℝ
  let F (X : E) := X - C (φ X)
  have hz : φ 0 = 0 := by
    have h := hφ.1.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have ph (s : ℝ) (X : E) (hs : 0 ≤ s) : φ (s • X) = s * φ X := by
    rcases hs.eq_or_lt with h|h
    · subst s; simp [hz]
    · exact hφ.1.2.2 _ _ h
  have sub (X Y : E) := hφ.2 X Y
  have hedge : ∃ Y : E, 0 < φ Y + φ (-Y) := by
    by_contra! h
    have odd (X : E) : φ (-X) = -φ X := by
      have h1 := sub X (-X)
      rw [add_neg_cancel, hz] at h1
      linarith [h X]
    have add (X Y : E) : φ (X+Y) = φ X + φ Y := by
      apply le_antisymm (sub X Y)
      have hh := sub (X+Y) (-Y)
      rw [add_neg_cancel_right, odd] at hh
      linarith
    have allph (s : ℝ) (X : E) : φ (s • X) = s * φ X := by
      by_cases hs : 0 ≤ s
      · exact ph _ _ hs
      have h := ph (-s) X (by linarith)
      rw [neg_smul, odd] at h
      linarith
    exact hnl (fun X Y a b => by rw [add, allph, allph])
  obtain ⟨Y, hY⟩ := hedge
  let g := φ Y + φ (-Y)
  have hgp : 0 < g := hY
  have Fscale (s : ℝ) (Z : E) (hs : 0 ≤ s) : F (s • Z) = s • F Z := by
    simp only [F, ph s Z hs, smul_sub]
    rfl
  have hpair : F Y + F (C 1 - Y) = - C g := by
    have hb : φ (C 1 - Y) = φ (-Y) + 1 := by
      rw [sub_eq_neg_add]
      exact hφ.1.2.1 _ _
    simp only [F, hb, map_add, g]
    abel
  have rep (Z : E) (hz' : φ Z ≤ 0) : ∀ᶠ θ : ℝ in atTop,
      ∃ l ∈ Set.Ico (0 : ℝ) (1/2), ∃ X : E,
        Z = (1 - 2*l) • F X + l • F (θ • Y) + l • F (θ • (C 1 - Y)) := by
    filter_upwards [eventually_gt_atTop (max 0 (-2 * φ Z / g))] with θ hθ
    have hθp := lt_of_le_of_lt (le_max_left _ _) hθ
    have hsize := (div_lt_iff₀ hgp).mp (lt_of_le_of_lt (le_max_right _ _) hθ)
    let l := -φ Z / (θ*g)
    have hden := mul_pos hθp hgp
    have h0 : 0 ≤ l := div_nonneg (neg_nonneg.mpr hz') hden.le
    have hlt : l < 1/2 := (div_lt_iff₀ hden).mpr (by linarith)
    let a := 1 - 2*l
    have ha : 0 < a := by dsimp [a]; linarith
    have hh : l*θ*g = -φ Z := by dsimp [l]; field_simp
    refine ⟨l, ⟨h0, hlt⟩, a⁻¹ • Z, ?_⟩
    change Z = a • F (a⁻¹ • Z) + _ + _
    rw [Fscale _ _ (inv_pos.mpr ha).le, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
      Fscale θ _ hθp.le, Fscale θ _ hθp.le, add_assoc, ← smul_add, ← smul_add, hpair,
      smul_neg, smul_neg, smul_smul]
    change Z = Z - C (φ Z) + -((l*θ) • C g)
    rw [← C.map_smul, smul_eq_mul, hh, map_neg, neg_neg, sub_add_cancel]
  refine ⟨?_, ⟨Y, hY, rep⟩⟩
  change convexHull ℝ (Set.range F) = _
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨X, rfl⟩
      have hh := hφ.1.2.1 X (-φ X)
      change φ (X - Lp.const ⊤ P (φ X)) ≤ 0
      rw [map_neg] at hh
      rw [sub_eq_add_neg, hh]; linarith
    · intro X hx Y hy a b ha hb _
      change φ (a • X + b • Y) ≤ 0
      apply (sub _ _).trans
      rw [ph _ _ ha, ph _ _ hb]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  · intro Z hz'
    obtain ⟨θ, l, hl, X, he⟩ := (rep Z hz').exists
    let H := convexHull ℝ (Set.range F)
    have mem (W : E) : F W ∈ H := subset_convexHull ℝ _ ⟨W, rfl⟩
    have cv := convex_convexHull ℝ (Set.range F)
    have mid := cv (mem (θ • Y)) (mem (θ • (C 1-Y))) (show 0 ≤ (1/2 : ℝ) by norm_num)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    have comb := cv (mem X) mid (show 0 ≤ 1-2*l by linarith [hl.2])
      (show 0 ≤ 2*l by linarith [hl.1]) (by ring)
    rw [smul_add, smul_smul, smul_smul, show 2*l*(1/2) = l by ring, ← add_assoc, ← he] at comb
    exact comb

private def four {k : ℕ} {E : Type*} [Zero E] (a b c d : E) : Fin (k+4) → E :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d 0)))

private theorem four_weights {k : ℕ} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a+b+c+d=1) :
    four (k:=k) a b c d ∈ stdSimplex ℝ _ := by
  constructor
  · simp [four, Fin.forall_fin_succ, ha, hb, hc, hd]
  · simpa [four, Fin.sum_univ_succ, add_assoc] using hs

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ)
    (hnl : ¬ IsLinear φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) (hPC : AxPC D) :
    ∀ β : ℝ, 0 < β →
      (∀ X : Lp ℝ ⊤ P, rhoBeta φ D β X ≠ ⊥ ∧ rhoBeta φ D β X ≠ ⊤) ∧
        IsCoherent (fun X => (rhoBeta φ D β X).toReal) := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk
  subst n
  intro β hβ
  have hp := (representation' φ hφ.1 D hNonneg hLI hSI hR hN hC).1 β hβ
  have sandwich := (sandwich' φ hφ.1 D hNonneg hLI hSI hR hN hC).2 hφ.2 β hβ
  let r (Z : Lp ℝ ⊤ P) := (rhoBeta φ D β Z).toReal
  have fin (Z : Lp ℝ ⊤ P) : rhoBeta φ D β Z ≠ ⊥ ∧ rhoBeta φ D β Z ≠ ⊤ :=
    ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (sandwich Z), hp.1 Z⟩
  have er (Z) : (r Z : EReal) = rhoBeta φ D β Z := EReal.coe_toReal (fin Z).2 (fin Z).1
  have hr : IsMCP r := by
    refine ⟨fun X Y h => EReal.coe_le_coe_iff.mp ?_, ?_, ?_⟩
    · rw [er, er]; exact hp.2.1 _ _ h
    · intro X c
      apply EReal.coe_eq_coe_iff.mp
      rw [er, EReal.coe_add, er, hp.2.2.1]
    · intro l X hl
      apply EReal.coe_eq_coe_iff.mp
      rw [er, EReal.coe_mul, er, hp.2.2.2 _ _ hl]
  have zφ : φ 0 = 0 := by
    have h := hφ.1.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have ph (s : ℝ) (X : Lp ℝ ⊤ P) (hs : 0 ≤ s) : φ (s • X) = s * φ X := by
    rcases hs.eq_or_lt with hh|hh
    · subst s; simp [zφ]
    · exact hφ.1.2.2 _ _ hh
  let F (Z : Lp ℝ ⊤ P) := Z - Lp.const ⊤ P (φ Z)
  have zF (Z) : φ (F Z) = 0 := by
    simpa [F, sub_eq_add_neg] using hφ.1.2.1 Z (-φ Z)
  have monoR : Monotone (Rmap φ D) := fun _ _ h =>
    le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  have cut (W : Fin (k+4) → Lp ℝ ⊤ P) (hW : ∀ i, φ (W i) = 0) :
      D W ≤ β ↔ r (S W) ≤ 0 := by
    have he : phiCenter φ W = W := by funext i; simp [phiCenter, hW]
    have hc := (Rcenter φ hφ.1 D hNonneg hLI hSI hR hN hC).2 W
    have ht := Rlim φ hφ.1 D hNonneg hLI hSI hR hN hC W
    rw [he] at hc ht
    constructor
    · intro h
      apply EReal.coe_nonpos.mp
      rw [er]
      change rhoBeta φ D β (S W) ≤ ((0 : ℝ) : EReal)
      unfold rhoBeta; apply iInf₂_le (0 : ℝ)
      change Rmap φ D (S W - Lp.const ⊤ P 0) ≤ β
      simpa [hc] using h
    · intro h
      rw [← hc]
      apply le_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with c hc'
      have hcpos : 0 < c := hc'
      have hlt : rhoBeta φ D β (S W) < (c : EReal) := by rw [← er]; exact_mod_cast h.trans_lt hcpos
      unfold rhoBeta at hlt
      obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hmem, hmc⟩ := iInf_lt_iff.mp hm
      exact (monoR (sub_le_sub_left (const_mono' (EReal.coe_lt_coe_iff.mp hmc).le) _)).trans hmem
  have hrconv : Convex ℝ {Z : Lp ℝ ⊤ P | r Z ≤ 0} := by
    intro A hA B hB a b ha hb hab
    obtain ⟨Y, _, rep⟩ := (hullResult φ hφ hnl).2
    have subφ (Z) (hZ : r Z ≤ 0) : φ Z ≤ 0 := by
      have h := sandwich Z
      rw [← er] at h
      exact (EReal.coe_le_coe_iff.mp h).trans hZ
    obtain ⟨θ, h1, h2⟩ := ((rep A (subφ A hA)).and (rep B (subφ B hB))).exists
    obtain ⟨l, hl, U, hU⟩ := h1
    obtain ⟨m, hm, V, hV⟩ := h2
    let H := four (k:=k) (F U) (F V) (F (θ • Y)) (F (θ • (Lp.const ⊤ P 1-Y)))
    let w := four (k:=k) (1-2*l) 0 l l
    let v := four (k:=k) 0 (1-2*m) m m
    let W (p : Fin (k+4) → ℝ) := fun i => p i • H i
    have hH : ∀ i, φ (H i) = 0 := by simp [H, four, Fin.forall_fin_succ, zF, zφ]
    have eqA : S (W w) = A := by
      rw [hU]; simp [S, W, w, H, four, Fin.sum_univ_succ, F, add_assoc]
    have eqB : S (W v) = B := by
      rw [hV]; simp [S, W, v, H, four, Fin.sum_univ_succ, F, add_assoc]
    have hw : w ∈ stdSimplex ℝ _ := four_weights (by linarith [hl.2]) le_rfl hl.1 hl.1 (by ring)
    have hv : v ∈ stdSimplex ℝ _ := four_weights le_rfl (by linarith [hm.2]) hm.1 hm.1 (by ring)
    have hcut (p) (hp' : p ∈ stdSimplex ℝ (Fin (k+4))) :=
      cut (W p) (fun i => by simp only [W, ph _ _ (hp'.1 i), hH, mul_zero])
    have hcombo := hPC H (β : EReal) (x := w) ⟨hw, (hcut w hw).mpr (eqA ▸ hA)⟩
      (y := v) ⟨hv, (hcut v hv).mpr (eqB ▸ hB)⟩ ha hb hab
    have bound := (hcut _ hcombo.1).mp hcombo.2
    have es : S (W (a • w + b • v)) = a • S (W w) + b • S (W v) := by
      simp [S, W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_smul,
        Finset.smul_sum, Finset.sum_add_distrib]
    rwa [es, eqA, eqB] at bound
  refine ⟨fin, hr, ?_⟩
  intro X Y
  let C := Lp.const ⊤ P (E := ℝ)
  have center (Z) : r (Z - C (r Z)) = 0 := by
    simpa [C, sub_eq_add_neg] using hr.2.1 Z (-r Z)
  have hh := hrconv (x := X-C (r X)) (center X).le (y := Y-C (r Y)) (center Y).le
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  change r ((1/2 : ℝ) • _ + (1/2 : ℝ) • _) ≤ 0 at hh
  rw [← smul_add, hr.2.2 _ _ (by norm_num)] at hh
  have he : X - C (r X) + (Y - C (r Y)) = X+Y + C (-(r X+r Y)) := by rw [map_neg, map_add]; abel
  rw [he, hr.2.1] at hh
  change r (X+Y) ≤ r X + r Y
  linarith
