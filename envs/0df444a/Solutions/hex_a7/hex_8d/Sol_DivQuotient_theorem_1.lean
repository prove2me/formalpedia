-- Prove2me | solution 1 for DivQuotient.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:01:37.539798+00:00
-- url     : https://prove2.me/submissions/ab7c18fb-fcbf-4a87-bd43-8768d188610a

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

private theorem inf_levels_le {p q : ℝ → Prop}
    (hp : ∀ x, 0 < x → x ≠ 1 → p x → q x)
    (h1 : p 1 → ∀ y, 1 < y → q y) :
    (⨅ x ∈ {x : ℝ | 0 < x ∧ q x}, (x : EReal)) ≤
      ⨅ x ∈ {x : ℝ | 0 < x ∧ p x}, (x : EReal) := by
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨hx, hpx⟩ := hx
  by_cases he : x = 1
  · subst x
    by_contra! bad
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real bad
    have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
    exact hy'.not_ge (by apply iInf₂_le y; exact ⟨by linarith, h1 hpx y hy1⟩)
  · apply iInf₂_le x
    exact ⟨hx, hp x hx he hpx⟩

private theorem calibrated_only_if {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ)
    (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D)
    (hN : AxN φ D) (hC : AxCLsc φ D) :
    ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → EReal) (α : ℝ),
        α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsExtMCP (ρ β)) ∧
          IsDecreasingClass abar ρ ∧ ρ α = (fun X => (φ X : EReal)) ∧ D = DQ abar ρ α := by
  classical
  obtain ⟨hmcp, hdec, hrep⟩ := representation' φ hφ D hNonneg hLI hSI hR hN hC
  have hs := (sandwich' φ hφ D hNonneg hLI hSI hR hN hC).1
  let r := rhoBeta φ D
  let g (b : ℝ) (X : Lp ℝ ⊤ P) : EReal := if b = 1 then (φ X : EReal) else r b X
  have below (x : ℝ) (h : 0 < x) (hx : x < 1) (X) : (φ X : EReal) ≤ r x X := by
    have hh := (hs (1-x) (by linarith) X).1 (by linarith)
    simpa [r] using hh
  have above (x : ℝ) (hx : 1 < x) (X) : r x X ≤ (φ X : EReal) := by
    have hh := (hs (x-1) (by linarith) X).2
    simpa [r] using hh
  have hgdec (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (X) : g b X ≤ g a X := by
    by_cases he : a = b
    · subst b; rfl
    have hab' := lt_of_le_of_ne hab he
    by_cases h1 : a = 1
    · subst a; simpa [g, hab'.ne'] using above b hab' X
    by_cases h2 : b = 1
    · subst b; simpa [g, h1] using below a ha hab' X
    simpa [g, h1, h2, r] using hdec a b ha hab X
  refine ⟨⊤, g, 1, ⟨zero_lt_one, EReal.coe_lt_top _⟩, ?_,
    (fun a ha b _ hab X => hgdec a b ha.1 hab X), ?_, ?_⟩
  · intro b hb
    by_cases he : b = 1
    · subst b
      rw [show g 1 = (fun X => (φ X : EReal)) by funext X; simp [g]]
      exact ⟨fun X => EReal.coe_ne_top _, fun X Y h => EReal.coe_le_coe_iff.mpr (hφ.1 X Y h),
        fun X c => by dsimp only; rw [hφ.2.1, EReal.coe_add],
        fun l X hl => by dsimp only; rw [hφ.2.2 _ _ hl, EReal.coe_mul]⟩
    · simpa [g, he, r] using hmcp b hb.1
  · funext X; simp [g]
  · funext X
    rw [hrep X]
    let T : EReal := ∑ i, (φ (X i) : EReal)
    have hc : (∑ i, g 1 (X i)) = T := by simp [T, g]
    simp only [DQ, alphaStar, hc, min_eq_right le_top, EReal.coe_one, div_one]
    have hset : IndexSet ⊤ = {b : ℝ | 0 < b} := by ext b; simp [IndexSet]
    rw [hset]
    change (⨅ b ∈ {b : ℝ | 0 < b ∧ r b (S X) ≤ T}, (b : EReal)) =
      ⨅ b ∈ {b : ℝ | 0 < b ∧ g b (S X) ≤ T}, (b : EReal)
    apply le_antisymm
    · apply inf_levels_le
      · intro x _ hx; simp [g, hx]
      · intro h y hy
        exact (above y hy _).trans (by simpa [g] using h)
    · apply inf_levels_le
      · intro x _ hx; simp [g, hx]
      · intro h y hy
        simpa [g, hy.ne'] using (hdec 1 y zero_lt_one hy.le (S X)).trans h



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

private theorem calibrated_if {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal) :
    (AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxCLsc φ D) ↔
      ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → EReal) (α : ℝ),
        α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsExtMCP (ρ β)) ∧
          IsDecreasingClass abar ρ ∧ ρ α = (fun X => (φ X : EReal)) ∧ D = DQ abar ρ α := by
  constructor
  · rintro ⟨hnn, hli, hsi, hr, hN, hc⟩
    exact calibrated_only_if φ hφ D hnn hli hsi hr hN hc
  · rintro ⟨abar, ρ, α, ha, hr, hd, hcal, rfl⟩
    exact calibrated_if hn φ abar ρ α ha hr hd hcal
