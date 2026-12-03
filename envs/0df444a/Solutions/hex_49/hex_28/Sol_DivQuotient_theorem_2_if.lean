-- Prove2me | solution 1 for DivQuotient.theorem_2_if
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:23:48.451345+00:00
-- url     : https://prove2.me/submissions/0eb54dd6-0500-49b3-91e3-a38f22a374f4

import Mathlib
import Definitions.hex_cb.hex_0e.Def_DivQuotient_DQ

open MeasureTheory Filter Topology DivQuotient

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

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
