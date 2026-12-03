-- Prove2me | solution 1 for DivQuotient.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:24:00.500424+00:00
-- url     : https://prove2.me/submissions/a98ff914-7822-4fa5-a6c7-329e2b0c3951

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

private theorem coherentFromPC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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



private theorem shortfall_cash {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A B : Lp ℝ ⊤ P) (c : ℝ) (h : ‖Lp.posPart (A-B)‖ ≤ c) :
    A ≤ B + Lp.const ⊤ P c := by
  let F := Lp.posPart (A-B)
  have hb : ∀ᵐ x ∂P, ‖F x‖ ≤ ‖F‖ := by
    simpa only [Lp.norm_def, toReal_eLpNorm (Lp.memLp F).1] using ae_le_lpNorm_exponent_top (Lp.memLp F)
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hb, Lp.coeFn_posPart (A-B), Lp.coeFn_sub A B, Lp.coeFn_add B (Lp.const ⊤ P c),
    Lp.coeFn_const (p := ⊤) (μ := P) (c := c)] with x hx hp hs ha hc
  change ‖(Lp.posPart (A-B)) x‖ ≤ ‖F‖ at hx
  rw [hp, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), hs] at hx
  rw [ha, Pi.add_apply, hc, Function.const_apply]
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans (hx.trans h))

private theorem fromMCP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (φ : Lp ℝ ⊤ P → ℝ) (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → EReal) (α : ℝ)
    (hα : α ∈ IndexSet abar) (hρ : ∀ β ∈ IndexSet abar, IsExtMCP (ρ β))
    (hdec : IsDecreasingClass abar ρ) (hρα : ρ α = fun X => (φ X : EReal)) :
    AxNonneg (DQ (n := n) abar ρ α) ∧ AxLI (DQ (n := n) abar ρ α) ∧
      AxSI (DQ (n := n) abar ρ α) ∧ AxR φ (DQ (n := n) abar ρ α) ∧
      AxN φ (DQ (n := n) abar ρ α) ∧ AxCLsc φ (DQ (n := n) abar ρ α) := by
  classical
  let V := Fin n → Lp ℝ ⊤ P
  let t (X : V) : ℝ := ∑ i, φ (X i)
  let ok (X : V) (b : ℝ) := ρ b (S X) ≤ (t X : EReal)
  let a (X : V) := alphaStar abar ρ α X
  have hs (X : V) : (∑ i, ρ α (X i)) = (t X : EReal) := by
    rw [hρα]
    let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
    exact (map_sum f _ _).symm
  have form (X : V) : a X = min abar (⨅ b ∈ {b : ℝ | b ∈ IndexSet abar ∧ ok X b}, (b : EReal)) := by
    simp only [a, alphaStar, hs, ok]
  have cap (X : V) : a X ≤ abar := by rw [form]; exact min_le_left _ _
  have upper (X : V) (b : ℝ) (hb : b ∈ IndexSet abar) (ho : ok X b) : a X ≤ (b : EReal) := by
    rw [form]; apply (min_le_right _ _).trans; apply iInf₂_le b; exact ⟨hb, ho⟩
  have lower (X : V) (z : EReal) (hz : z ≤ abar)
      (hf : ∀ b ∈ IndexSet abar, ok X b → z ≤ (b : EReal)) : z ≤ a X := by
    rw [form]; exact le_min hz (le_iInf₂ fun b h => hf b h.1 h.2)
  have compare (X Y : V) (h : ∀ b ∈ IndexSet abar, ok Y b → ok X b) : a X ≤ a Y :=
    lower Y _ (cap X) (fun b hb hy => upper X b hb (h b hb hy))
  have eqv (X Y : V) (h : ∀ b ∈ IndexSet abar, ok X b ↔ ok Y b) : a X = a Y :=
    le_antisymm (compare _ _ fun b hb => (h b hb).mpr) (compare _ _ fun b hb => (h b hb).mp)
  have hpos : 0 < (α : EReal) := EReal.coe_pos.mpr hα.1
  have a0 (X : V) : 0 ≤ a X :=
    lower X 0 (hpos.trans hα.2).le fun b hb _ => (EReal.coe_pos.mpr hb.1).le
  have cal (X : Lp ℝ ⊤ P) : ρ α X = (φ X : EReal) := congrFun hρα X
  have cashφ (X : Lp ℝ ⊤ P) (c : ℝ) : φ (X + Lp.const ⊤ P c) = φ X + c := by
    apply EReal.coe_eq_coe_iff.mp
    rw [EReal.coe_add, ← cal, ← cal]; exact (hρ α hα).2.2.1 _ _
  have scaleφ (l : ℝ) (X : Lp ℝ ⊤ P) (hl : 0 < l) : φ (l • X) = l * φ X := by
    apply EReal.coe_eq_coe_iff.mp
    rw [EReal.coe_mul, ← cal, ← cal]; exact (hρ α hα).2.2.2 _ _ hl
  have zφ : φ 0 = 0 := by
    have h := scaleφ 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have nonneg : AxNonneg (DQ (n := n) abar ρ α) := fun X => EReal.div_nonneg (a0 X) hpos.le
  have marg {X Y : V} (h : MargEquiv φ X Y) : t X = t Y :=
    Finset.sum_congr rfl (fun i _ => h i)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨nonneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro X c
    apply congrArg (fun z : EReal => z / (α : EReal))
    apply eqv
    intro b hb
    have hc : S (fun i => X i + Lp.const ⊤ P (c i)) = S X + Lp.const ⊤ P (∑ i, c i) := by
      simp [S, Finset.sum_add_distrib, map_sum]
    simp only [ok, hc, (hρ b hb).2.2.1, t, cashφ, Finset.sum_add_distrib, EReal.coe_add]
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right
  · intro l X hl
    apply congrArg (fun z : EReal => z / (α : EReal))
    apply eqv
    intro b hb
    have hc : S (l • X) = l • S X := by simp [S, Finset.smul_sum]
    simp only [ok, hc, (hρ b hb).2.2.2 l _ hl, t, Pi.smul_apply, scaleφ l _ hl,
      ← Finset.mul_sum, EReal.coe_mul]
    exact (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hl) (EReal.coe_ne_top l)).symm.trans
      (by rw [mul_comm (l : EReal), ← EReal.mul_div, EReal.div_self (EReal.coe_ne_bot l) (EReal.coe_ne_top l) (EReal.coe_ne_zero.mpr hl.ne'), mul_one])
  · intro X Y hm h
    apply EReal.div_le_div_right_of_nonneg hpos.le
    apply compare
    intro b hb ho
    change ρ b (S X) ≤ (t X : EReal)
    rw [marg hm]
    exact ((hρ b hb).2.1 _ _ h).trans ho
  · refine ⟨?_, ?_, ?_⟩
    · have hz : a 0 = 0 := by
        apply le_antisymm _ (a0 _)
        by_contra! bad
        obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real bad
        have hbi : b ∈ IndexSet abar := ⟨EReal.coe_pos.mp hb, hb'.trans_le (cap _)⟩
        apply hb'.not_ge (upper _ _ hbi ?_)
        have hh := (hρ b hbi).2.2.2 2 0 (by norm_num)
        rw [smul_zero] at hh
        have hbt := (hρ b hbi).1 0
        change ρ b (S 0) ≤ (t 0 : EReal)
        have ht0 : t 0 = 0 := by change (∑ _ : Fin n, φ 0) = 0; simp [zφ]
        rw [ht0, EReal.coe_zero, show S (0 : V) = 0 by change (∑ _ : Fin n, (0 : Lp ℝ ⊤ P)) = 0; simp]
        generalize hv : ρ b 0 = v at hh hbt ⊢
        induction v using EReal.rec with
        | bot => exact bot_le
        | top => exact (hbt rfl).elim
        | coe v =>
          have e : v = 2*v := by exact_mod_cast hh
          exact_mod_cast (show v ≤ 0 by linarith)
      change a 0 / (α : EReal) = 0
      rw [hz, EReal.zero_div]
    · intro X
      apply (EReal.div_le_iff_le_mul hpos (EReal.coe_ne_top _)).mpr
      rw [mul_one]
      apply upper _ _ hα
      have hx : S (fun _ : Fin n => X) = (n : ℝ) • X := by simp [S, Nat.cast_smul_eq_nsmul]
      simp [ok, hx, cal, scaleφ _ _ hn', t, nsmul_eq_mul]
    · intro Y ⟨X, hi, ht⟩
      apply (EReal.le_div_iff_mul_le hpos (EReal.coe_ne_top _)).mpr
      rw [one_mul]
      apply lower _ _ hα.2.le
      intro b hb ho
      by_contra! hlt
      have hh : t Y < (n : ℝ)*φ X := by
        simpa [t, nsmul_eq_mul] using (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun i _ => hi i))
      have he := (hρ α hα).2.1 _ _ ht
      rw [cal, scaleφ _ _ hn'] at he
      exact (EReal.coe_lt_coe_iff.mpr hh).not_ge ((he.trans (hdec b hb α hα (EReal.coe_lt_coe_iff.mp hlt).le _)).trans ho)
  · intro Y X hm hlim d hd
    by_cases hneg : d < 0
    · exact Eventually.of_forall (fun k => hneg.trans_le (nonneg _))
    have hda : d * (α : EReal) < a X := (EReal.lt_div_iff hpos (EReal.coe_ne_top _)).mp hd
    obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hda
    have hbi : b ∈ IndexSet abar := ⟨EReal.coe_pos.mp ((mul_nonneg (le_of_not_gt hneg) hpos.le).trans_lt hb),
      hb'.trans_le (cap X)⟩
    have hnot : (t X : EReal) < ρ b (S X) := lt_of_not_ge (fun ho => hb'.not_ge (upper X b hbi ho))
    obtain ⟨s, hsx, hsρ⟩ := EReal.exists_between_coe_real hnot
    have heps : 0 < s - t X := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsx)
    filter_upwards [hlim.eventually (gt_mem_nhds heps)] with k hk
    have ord := shortfall_cash (S X) (S (Y k)) (s - t X) (le_of_lt (show _ < _ from hk))
    have large := (hρ b hbi).2.1 _ _ ord
    rw [(hρ b hbi).2.2.1] at large
    have fail : ¬ok (Y k) b := by
      intro ho
      change ρ b (S (Y k)) ≤ (t (Y k) : EReal) at ho
      rw [marg (hm k)] at ho
      have h := large.trans (add_le_add ho (le_refl ((s - t X : ℝ) : EReal)))
      rw [← EReal.coe_add, add_sub_cancel] at h
      exact hsρ.not_ge h
    apply (EReal.lt_div_iff hpos (EReal.coe_ne_top _)).mpr
    apply hb.trans_le (lower _ _ hbi.2.le ?_)
    intro γ hγ ho
    by_contra! hlt
    exact fail ((hdec γ hγ b hbi (EReal.coe_lt_coe_iff.mp hlt).le _).trans ho)

private theorem sublin0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Lp ℝ ⊤ P → ℝ} (h : IsSublinear f) : f 0 = 0 := by
  have hh := h.2 2 0 (by norm_num)
  rw [smul_zero] at hh; linarith

private theorem sublin_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Lp ℝ ⊤ P → ℝ} (h : IsSublinear f) (a : ℝ) (X : Lp ℝ ⊤ P) (ha : 0 ≤ a) :
    f (a • X) = a * f X := by
  rcases ha.eq_or_lt with he|he
  · subst a; simp [sublin0 h]
  · exact h.2 _ _ he

private theorem pc_sublinear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ) (hα : α ∈ IndexSet abar)
    (hρ : ∀ β ∈ IndexSet abar, IsSublinear (ρ β))
    (hdec : IsDecreasingClass abar (fun b X => (ρ b X : EReal))) :
    AxPC (DQ (n := n) abar (fun b X => (ρ b X : EReal)) α) := by
  classical
  intro X d w hw v hv a b ha hb hab
  obtain ⟨hw, hwd⟩ := hw
  obtain ⟨hv, hvd⟩ := hv
  let W (p : Fin n → ℝ) := fun i => p i • X i
  let T (p : Fin n → ℝ) := ∑ i, ρ α (W p i)
  let z (p : Fin n → ℝ) := alphaStar abar (fun b X => (ρ b X : EReal)) α (W p)
  have ha' := EReal.coe_pos.mpr hα.1
  have form (p : Fin n → ℝ) : z p = min abar
      (⨅ c ∈ {c : ℝ | c ∈ IndexSet abar ∧ ρ c (S (W p)) ≤ T p}, (c : EReal)) := by
    let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
    have ht : (T p : EReal) = ∑ i, (ρ α (W p i) : EReal) := map_sum f _ _
    simp only [z, alphaStar, ← ht, EReal.coe_le_coe_iff]
  have wd := (EReal.div_le_iff_le_mul ha' (EReal.coe_ne_top _)).mp hwd
  have vd := (EReal.div_le_iff_le_mul ha' (EReal.coe_ne_top _)).mp hvd
  change z w ≤ ↑α * d at wd
  change z v ≤ ↑α * d at vd
  refine ⟨convex_stdSimplex ℝ _ hw hv ha hb hab, (EReal.div_le_iff_le_mul ha' (EReal.coe_ne_top _)).mpr ?_⟩
  change z (a • w + b • v) ≤ ↑α * d
  by_contra! bad
  obtain ⟨γ, hγ, hlt⟩ := EReal.exists_between_coe_real bad
  have hcap (p) : z p ≤ abar := by rw [form]; exact min_le_left _ _
  have hz : 0 ≤ z w := by
    rw [form]; exact le_min (ha'.trans hα.2).le (le_iInf₂ fun i hi => (EReal.coe_pos.mpr hi.1.1).le)
  have hγi : γ ∈ IndexSet abar := ⟨EReal.coe_pos.mp ((hz.trans wd).trans_lt hγ), hlt.trans_le (hcap _)⟩
  have feasible (p) (hp : z p < γ) : ρ γ (S (W p)) ≤ T p := by
    rw [form] at hp
    have hi := (min_lt_iff.mp hp).resolve_left hγi.2.not_gt
    obtain ⟨c, hc⟩ := iInf_lt_iff.mp hi
    obtain ⟨⟨hci, hcok⟩, hcg⟩ := iInf_lt_iff.mp hc
    exact (EReal.coe_le_coe_iff.mp (hdec c hci γ hγi (EReal.coe_lt_coe_iff.mp hcg).le _)).trans hcok
  have TL (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ _) : T p = ∑ i, p i * ρ α (X i) :=
    Finset.sum_congr rfl (fun i _ => sublin_smul (hρ _ hα) _ _ (hp.1 i))
  have hmix := convex_stdSimplex ℝ _ hw hv ha hb hab
  have tadd : T (a • w + b • v) = a*T w+b*T v := by
    rw [TL _ hmix, TL _ hw, TL _ hv]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.mul_sum, Finset.sum_add_distrib]
  have sadd : S (W (a • w + b • v)) = a • S (W w) + b • S (W v) := by
    simp [W, S, Finset.smul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, smul_smul, Finset.sum_add_distrib]
  apply hlt.not_ge
  rw [form]; apply (min_le_right _ _).trans; apply iInf₂_le γ
  refine ⟨hγi, ?_⟩
  rw [sadd, tadd]
  apply ((hρ _ hγi).1 _ _).trans
  rw [sublin_smul (hρ _ hγi) _ _ ha, sublin_smul (hρ _ hγi) _ _ hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (feasible w (wd.trans_lt hγ)) ha)
    (mul_le_mul_of_nonneg_left (feasible v (vd.trans_lt hγ)) hb)

private theorem coherentIf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ)
    (hnl : ¬ IsLinear φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (h : ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
      α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
        IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
        D = DQ abar (fun β X => (ρ β X : EReal)) α) :
    AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D := by
  classical
  obtain ⟨abar, ρ, α, hα, hρ, hdec, hcal, rfl⟩ := h
  let Q := DQ (n:=n) abar (fun b X => (ρ b X : EReal)) α
  have hext (b) (hb : b ∈ IndexSet abar) : IsExtMCP (fun X => (ρ b X : EReal)) := by
    obtain ⟨⟨hm, hc, hp⟩, _⟩ := hρ b hb
    exact ⟨fun _ => EReal.coe_ne_top _, fun X Y h => EReal.coe_le_coe_iff.mpr (hm X Y h),
      fun X c => by dsimp only; rw [hc, EReal.coe_add],
      fun l X h => by dsimp only; rw [hp _ _ h, EReal.coe_mul]⟩
  obtain ⟨hnn, hli, hsi, hr, hn', hc⟩ := fromMCP (by omega : 0 < n) φ abar
    (fun b X => (ρ b X : EReal)) α hα hext hdec (by simp [hcal])
  have hsub (b) (hb : b ∈ IndexSet abar) : IsSublinear (ρ b) := ⟨(hρ _ hb).2, (hρ _ hb).1.2.2⟩
  refine ⟨hnn, hli, hsi, hr, hn', ?_, pc_sublinear _ _ _ hα hsub hdec⟩
  have upper (X : Fin n → Lp ℝ ⊤ P) : Q X ≤ 1 := by
    apply (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hα.1) (EReal.coe_ne_top _)).mpr
    rw [mul_one]
    unfold alphaStar
    apply (min_le_right _ _).trans; apply iInf₂_le α
    refine ⟨hα, ?_⟩
    let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
    have ht : ((∑ i, ρ α (X i) : ℝ) : EReal) = ∑ i, (ρ α (X i) : EReal) := map_sum f _ _
    rw [← ht]; apply EReal.coe_le_coe_iff.mpr
    have bound (s : Finset (Fin n)) : ρ α (∑ i ∈ s, X i) ≤ ∑ i ∈ s, ρ α (X i) := by
      induction s using Finset.induction_on with
      | empty => simp [sublin0 (hsub _ hα)]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact ((hsub _ hα).1 _ _).trans (add_le_add (le_refl _) ih)
    exact bound _
  have realQ (X) : ((Q X).toReal : EReal) = Q X :=
    EReal.coe_toReal (ne_top_of_le_ne_top (by exact EReal.coe_ne_top 1) (upper X))
      (ne_bot_of_le_ne_bot (by exact EReal.coe_ne_bot 0) (hnn X))
  intro Y X hm hlim
  apply tendsto_order.mpr
  constructor
  · intro d hd
    exact Eventually.of_forall fun _ => hd.trans_le (le_max_right _ _)
  · intro d hd
    obtain ⟨e, he, hed⟩ := EReal.exists_between_coe_real hd
    have hh : (( (Q X).toReal - e : ℝ) : EReal) < Q X := by
      conv_rhs => rw [← realQ X]
      exact_mod_cast sub_lt_self _ (EReal.coe_pos.mp he)
    filter_upwards [hc Y X hm hlim _ hh] with k hk
    change _ < Q (Y k) at hk
    rw [← realQ (Y k)] at hk
    change max (Q X - Q (Y k)) 0 < d
    rw [← realQ X, ← realQ (Y k), ← EReal.coe_sub]
    apply max_lt _ hd
    exact (EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hk])).trans hed

private theorem rightCont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) (X : Lp ℝ ⊤ P) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun γ : ℝ => rhoBeta φ D γ X) (𝓝[>] β) (𝓝 (rhoBeta φ D β X)) := by
  have monoR : Monotone (Rmap φ D) := fun _ _ h =>
    le_iInf₂ fun W hW => iInf₂_le W (h.trans hW)
  have cm {a b : ℝ} (hab : a ≤ b) : Lp.const ⊤ P a ≤ Lp.const ⊤ P b := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_const (p := ⊤) (μ := P) (c := a),
      Lp.coeFn_const (p := ⊤) (μ := P) (c := b)] with x ha hb
    simpa only [ha, hb, Function.const_apply] using hab
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨m, hdm, hm⟩ := EReal.exists_between_coe_real hd
    have hfail : (β : EReal) < Rmap φ D (X - Lp.const ⊤ P m) := by
      apply lt_of_not_ge
      intro h
      exact hm.not_ge (by unfold rhoBeta; apply iInf₂_le m; exact h)
    obtain ⟨γ, hβγ, hγ⟩ := EReal.exists_between_coe_real hfail
    filter_upwards [(gt_mem_nhds (EReal.coe_lt_coe_iff.mp hβγ)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] β ≤ 𝓝 β)] with t ht
    apply hdm.trans_le
    apply le_iInf₂
    intro a ha
    apply EReal.coe_le_coe_iff.mpr
    by_contra! ham
    have h := monoR (sub_le_sub_left (cm ham.le) X)
    exact hγ.not_ge (((h.trans (show Rmap φ D _ ≤ (t : EReal) from ha)).trans
      (EReal.coe_le_coe_iff.mpr (le_of_lt (show t < γ from ht)))))
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply lt_of_le_of_lt _ hd
    apply le_iInf₂
    intro a ha
    unfold rhoBeta
    apply iInf₂_le a
    exact (show Rmap φ D _ ≤ (β : EReal) from ha).trans
      (EReal.coe_le_coe_iff.mpr (le_of_lt (show β < t from ht)))

private theorem printed_lsc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {φ : Lp ℝ ⊤ P → ℝ} {D : (Fin n → Lp ℝ ⊤ P) → EReal} (hc : AxC φ D) :
    AxCLsc φ D := by
  intro Y X hm ht d hd
  obtain ⟨v, hdv, hv⟩ := EReal.exists_between_coe_real hd
  obtain ⟨u, hdu, huv⟩ := EReal.exists_between_coe_real hdv
  have hp : (0 : EReal) < ((v-u : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr (EReal.coe_lt_coe_iff.mp huv))
  filter_upwards [(hc Y X hm ht).eventually (gt_mem_nhds hp)] with k hk
  by_contra! hlow
  have hh := EReal.sub_le_sub hv.le (hlow.trans hdu.le)
  rw [← EReal.coe_sub] at hh
  exact (not_lt_of_ge (hh.trans (le_max_left _ _))) hk

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ) (hnl : ¬ IsLinear φ)
    (D : (Fin n → Lp ℝ ⊤ P) → EReal) :
    (AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D) ↔
      ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
        α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
          IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
          D = DQ abar (fun β X => (ρ β X : EReal)) α := by
  classical
  constructor
  · rintro ⟨hnn, hli, hsi, hr, hN, hc, hpc⟩
    have hlsc := printed_lsc hc
    obtain ⟨_, hd, hrep⟩ := representation' φ hφ.1 D hnn hli hsi hr hN hlsc
    obtain ⟨hs, hlo⟩ := sandwich' φ hφ.1 D hnn hli hsi hr hN hlsc
    have hcoh := coherentFromPC hn φ hφ hnl D hnn hli hsi hr hN hlsc hpc
    let g (b : ℝ) (X : Lp ℝ ⊤ P) := (rhoBeta φ D b X).toReal
    have lift (b : ℝ) (hb : 0 < b) (X) : (g b X : EReal) = rhoBeta φ D b X :=
      EReal.coe_toReal ((hcoh b hb).1 X).2 ((hcoh b hb).1 X).1
    have h1 (X) : rhoBeta φ D 1 X = (φ X : EReal) := by
      refine le_antisymm ?_ (hlo hφ.2 1 zero_lt_one X)
      apply le_of_tendsto (rightCont φ hφ.1 D hnn hli hsi hr hN hlsc X 1 zero_lt_one)
      filter_upwards [self_mem_nhdsWithin] with b hb
      have hb' : 1 < b := hb
      simpa using (hs (b-1) (by linarith) X).2
    have cal : g 1 = φ := by
      funext X
      apply EReal.coe_eq_coe_iff.mp
      rw [lift 1 zero_lt_one, h1]
    refine ⟨⊤, g, 1, ⟨zero_lt_one, EReal.coe_lt_top _⟩, fun b hb => (hcoh b hb.1).2,
      ?_, cal, ?_⟩
    · intro b hb c hc' hbc X
      dsimp only
      rw [lift b hb.1, lift c hc'.1]
      exact hd b c hb.1 hbc X
    · funext X
      rw [hrep X]
      simp only [DQ, alphaStar, EReal.coe_one, div_one, min_eq_right le_top, cal]
      congr 1
      ext b
      simp only [Set.mem_setOf_eq, IndexSet, EReal.coe_lt_top, and_true]
      by_cases hb : 0 < b
      · rw [lift b hb]
      · simp [hb]
  · exact coherentIf hn φ hφ hnl D
