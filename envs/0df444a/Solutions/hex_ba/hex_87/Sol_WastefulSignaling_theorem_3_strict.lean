-- Prove2me | solution 1 for WastefulSignaling.theorem_3_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:59:51.304264+00:00
-- url     : https://prove2.me/submissions/213d642f-046c-4495-b805-a336743dde9d

import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open WastefulSignaling Set Filter Topology MeasureTheory
open scoped ENNReal
namespace WasteProof
variable {b : ℝ≥0∞} {s : ℝ} {B D A : ℝ → ℝ} {S : ℝ → ℝ≥0∞}

private lemma posmem {T x : ℝ} (ht : T ∈ posTypes b) (hx : x ∈ Ioc 0 T) :
    x ∈ posTypes b := ⟨hx.1,(ENNReal.ofReal_le_ofReal hx.2).trans ht.2⟩

private lemma intmem {T x : ℝ} (ht : T ∈ posTypes b) (hx : x ∈ Ioo 0 T) :
    x ∈ interiorTypes b := ⟨hx.1,(ENNReal.ofReal_lt_ofReal_iff ht.1).2 hx.2 |>.trans_le ht.2⟩

private lemma typemem {T x : ℝ} (ht : T ∈ posTypes b) (hx : x ∈ Icc 0 T) :
    x ∈ typeSpace b := ⟨hx.1,(ENNReal.ofReal_le_ofReal hx.2).trans ht.2⟩

private lemma benefit_reg (e : IsMultiplicativeEnv b s B D S) {T : ℝ} (ht : T ∈ posTypes b) :
    ContinuousOn B (Icc 0 T) ∧ B 0 = 0 ∧ ∀ x ∈ Ioo 0 T, 0 < deriv B x := by
  have he := e.2.2.2.2.1
  have hs := e.1.ne'
  have eq : (fun x => s⁻¹ * (s * B x)) = B := by ext; field_simp
  refine ⟨eq ▸ ContinuousOn.const_mul (he.2.1.mono (fun _ h => typemem ht h)) _, ?_, ?_⟩
  · exact (mul_eq_zero.mp he.2.2.1).resolve_left hs
  intro x hx
  have hd := he.2.2.2.2 x (intmem ht hx)
  rw [deriv_const_mul_field] at hd
  exact pos_of_mul_pos_right hd e.1.le

private noncomputable def R (S : ℝ → ℝ≥0∞) (x : ℝ) := (S x).toReal
private noncomputable def K (D : ℝ → ℝ) := deriv (fun a => (ENNReal.ofReal (D a)).toReal) 1

private lemma marg (x : ℝ) :
    costDerivA (mulCost D S) 1 x = K D * R S x := by
  simp [costDerivA,mulCost,ENNReal.toReal_mul,deriv_mul_const_field,K,R]

private lemma strain_reg (e : IsMultiplicativeEnv b s B D S) {T : ℝ} (ht : T ∈ posTypes b) :
    (∀ x ∈ Ioc 0 T, 0 < R S x) ∧ ContinuousOn (R S) (Ioc 0 T) ∧
    ∀ x ∈ Ioo 0 T, deriv (R S) x < 0 := by
  have hc := e.2.2.2.2.2
  have hp (x) (hx : x ∈ posTypes b) := (hc.2.2.2.1 1 one_pos x hx).2
  have hk : 0 < K D := pos_of_mul_pos_left ((marg T) ▸ hp T ht) ENNReal.toReal_nonneg
  have eq : (fun x => (K D)⁻¹ * costDerivA (mulCost D S) 1 x) = R S := by
    ext x; rw [marg]; field_simp
  refine ⟨fun x hx => pos_of_mul_pos_right ((marg x) ▸ hp x (posmem ht hx)) hk.le, ?_, ?_⟩
  · rw [← eq]
    apply ContinuousOn.const_mul
    exact hc.2.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨show (0:ℝ) < 1 from one_pos,posmem ht hx⟩)
  intro x hx
  have h := hc.2.2.2.2.2.1 1 one_pos x (posmem ht ⟨hx.1,hx.2.le⟩)
  have hn : posTypes b ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
    (fun y hy => posmem ht ⟨hy.1,hy.2.le⟩)
  rw [derivWithin_of_mem_nhds hn] at h
  simp_rw [marg] at h
  rw [deriv_const_mul_field] at h
  exact neg_of_mul_neg_right h hk.le

private noncomputable def F (s : ℝ) (D A : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else D (A x) / s

private lemma incentive (e : IsMultiplicativeEnv b s B D S)
    (a : IsSeparatingEqPure b (fun t => s * B t) (mulCost D S) A) {T : ℝ} (ht : T ∈ posTypes b) :
    (∀ x ∈ Ioc 0 T, 0 ≤ F s D A x ∧ F s D A x ≤ B x / R S x) ∧
    (∀ x ∈ Ioc 0 T, ∀ y ∈ Ioc 0 T, (B y - B x) / R S x ≤ F s D A y - F s D A x) := by
  obtain ⟨hact, _, bel, _, hb, hsep, hic⟩ := a
  have act (x) (hx : x ∈ typeSpace b) : 0 ≤ A x := by
    by_contra! hn
    simpa [Measure.dirac_apply_of_mem (show A x ∈ Iio 0 from hn)] using (hact x hx).2
  have hc := e.2.2.2.2.2
  have hn := e.2.2.2.2.1.1
  have ri (x) (hx : x ∈ Ioc 0 T) (v : ℝ) (hv : 0 ≤ v) :
      s * B (bel v) + D (A x) * R S x ≤ s * B x + D v * R S x := by
    have tx := typemem ht ⟨hx.1.le,hx.2⟩
    have px := posmem ht hx
    have i := hic x tx
    rw [ae_dirac_eq, eventually_pure] at i
    have H := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hc.1 v hv x px⟩) (i v hv)
    dsimp only at H
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ (act x tx) x px),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ hv x px)] at H
    simpa only [ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ (act x tx) x px),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ hv x px), mulCost, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (e.2.1 _ (act x tx)), ENNReal.toReal_ofReal (e.2.1 _ hv),
      ENNReal.toReal_ofReal (hn _ tx), ENNReal.toReal_ofReal (hn _ (hb _ hv)), R] using H
  have hr := (strain_reg e ht).1
  constructor
  · intro x hx
    have dn := e.2.1 _ (act x (typemem ht ⟨hx.1.le,hx.2⟩))
    have h0 : D 0 = 0 := by
      have hz := hc.2.2.1 x (posmem ht hx)
      rcases mul_eq_zero.mp hz with h|h
      · exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (e.2.1 _ le_rfl)
      · exact False.elim (e.2.2.1 _ (typemem ht ⟨hx.1.le,hx.2⟩) h)
    have h := ri x hx 0 le_rfl
    rw [h0, zero_mul, add_zero] at h
    have hn0 := hn _ (hb 0 le_rfl)
    simp only [F, if_neg hx.1.ne']
    refine ⟨div_nonneg dn e.1.le, ?_⟩
    rw [div_le_div_iff₀ e.1 (hr x hx)]
    linarith
  · intro x hx y hy
    have ty := typemem ht ⟨hy.1.le,hy.2⟩
    have i := ri x hx (A y) (act y ty)
    have h := hsep y ty
    rw [ae_dirac_eq, eventually_pure] at h
    rw [h] at i
    simp only [F,if_neg hx.1.ne',if_neg hy.1.ne', ← sub_div]
    rw [div_le_div_iff₀ (hr x hx) e.1]
    linarith

private lemma primitive (e : IsMultiplicativeEnv b s B D S)
    (a : IsSeparatingEqPure b (fun t => s * B t) (mulCost D S) A) {T : ℝ} (ht : T ∈ posTypes b) :
    ContinuousOn (F s D A) (Icc 0 T) ∧
    ∀ x ∈ Ioo 0 T, HasDerivAt (F s D A) (deriv B x / R S x) x := by
  obtain ⟨bound, ic⟩ := incentive e a ht
  obtain ⟨rp,rc,rd⟩ := strain_reg e ht
  obtain ⟨bc,bz,bd⟩ := benefit_reg e ht
  have anti : AntitoneOn (R S) (Ioc 0 T) :=
    (strictAntiOn_of_deriv_neg (convex_Ioc ..) rc (by rwa [interior_Ioc])).antitoneOn
  have hT : T ∈ Ioc 0 T := ⟨ht.1,le_rfl⟩
  have bounds (x y) (hx : x ∈ Ioc 0 T) (hy : y ∈ Ioc 0 T) :
      (B y - B x) / R S x ≤ F s D A y - F s D A x ∧
      F s D A y - F s D A x ≤ (B y - B x) / R S y := by
    refine ⟨ic x hx y hy, ?_⟩
    have h := ic y hy x hx
    rw [← neg_sub (B y), neg_div] at h
    linarith
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with hz|hp
    · subst x
      have hu : ∀ x ∈ Icc 0 T, F s D A x ≤ B x / R S T := by
        intro x hx
        rcases hx.1.eq_or_lt with hz|hp
        · subst x; simp [F,bz]
        have px : x ∈ Ioc 0 T := ⟨hp,hx.2⟩
        have h := bound x px
        exact h.2.trans (div_le_div_of_nonneg_left
          (nonneg_of_mul_nonneg_right (e.2.2.2.2.1.1 _ (typemem ht hx)) e.1) (rp _ hT) (anti px hT hx.2))
      have hl : ∀ x ∈ Icc 0 T, 0 ≤ F s D A x := by
        intro x hx
        rcases hx.1.eq_or_lt with hz|hp
        · subst x; simp [F]
        exact (bound _ ⟨hp,hx.2⟩).1
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := F s D A)
        (g := fun _ => 0) (h := fun x => B x / R S T)
      · simpa [F] using (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[Icc 0 T] 0))
      · simpa [bz,F] using (bc 0 hx).tendsto.div_const (R S T)
      · exact Filter.mem_of_superset self_mem_nhdsWithin hl
      · exact Filter.mem_of_superset self_mem_nhdsWithin hu
    · have px : x ∈ Ioc 0 T := ⟨hp,hx.2⟩
      have ev : ∀ᶠ y in 𝓝[Icc 0 T] x, y ∈ Ioc 0 T := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with y hy hy' using ⟨hy',hy.2⟩
      have rlim := (rc x px).tendsto.mono_left (show 𝓝[Icc 0 T] x ≤ 𝓝[Ioc 0 T] x from le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ev))
      have blim := (bc x hx).tendsto.sub_const (B x)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := F s D A)
        (g := fun y => (B y - B x) / R S x + F s D A x)
        (h := fun y => (B y - B x) / R S y + F s D A x)
      · simpa using (blim.div_const (R S x)).add_const (F s D A x)
      · simpa using (blim.div rlim (rp _ px).ne').add_const (F s D A x)
      · filter_upwards [ev] with y hy using by linarith [(bounds x y px hy).1]
      · filter_upwards [ev] with y hy using by linarith [(bounds x y px hy).2]
  · intro x hx
    have px : x ∈ Ioc 0 T := ⟨hx.1,hx.2.le⟩
    have hn : Ioc 0 T ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ioc_self
    have rl := (rc x px).continuousAt hn
    have db := (differentiableAt_of_deriv_ne_zero (bd x hx).ne').hasDerivAt.tendsto_slope
    have l := db.div_const (R S x)
    have u := db.div (rl.tendsto.mono_left nhdsWithin_le_nhds) (rp _ px).ne'
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using l.min u) (by simpa using l.max u)
    all_goals
      filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with y hy hn'
      have h := bounds x y px hy
      simp only [slope_def_field]
      have ne : y ≠ x := hn'
      rcases lt_or_gt_of_ne ne with hl|hl
      all_goals
        try simp only [Pi.min_apply, Pi.max_apply, Pi.div_apply, slope_def_field]
        first
        | apply min_le_of_right_le; rw [div_right_comm]; exact (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h.2 (inv_nonpos.mpr (sub_nonpos.mpr hl.le)))
        | apply min_le_of_left_le; rw [div_right_comm]; exact div_le_div_of_nonneg_right h.1 (sub_nonneg.mpr hl.le)
        | apply le_max_of_le_left; rw [div_right_comm (B y - B x)]; exact (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h.1 (inv_nonpos.mpr (sub_nonpos.mpr hl.le)))
        | apply le_max_of_le_right; rw [div_right_comm (B y - B x)]; exact div_le_div_of_nonneg_right h.2 (sub_nonneg.mpr hl.le)
private noncomputable def G (B : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (x : ℝ) := B x / R S x
private noncomputable def U (B : ℝ → ℝ) (x : ℝ) := deriv B x / B x
private noncomputable def Vv (S : ℝ → ℝ≥0∞) (x : ℝ) := -deriv (R S) x / R S x
private noncomputable def W (s : ℝ) (B D A : ℝ → ℝ) (S : ℝ → ℝ≥0∞) (x : ℝ) :=
  F s D A x / G B S x

private lemma model (e : IsMultiplicativeEnv b s B D S)
    (a : IsSeparatingEqPure b (fun t => s * B t) (mulCost D S) A) {T : ℝ} (ht : T ∈ posTypes b) :
    ContinuousOn (G B S) (Icc 0 T) ∧ G B S 0 = 0 ∧
    (∀ x ∈ Ioc 0 T, 0 < G B S x ∧ 0 ≤ W s B D A S x ∧ W s B D A S x ≤ 1 ∧
      waste (fun t => s * B t) (mulCost D S) A x = W s B D A S x) ∧
    ∀ x ∈ Ioo 0 T, 0 < U B x ∧ 0 < Vv S x ∧
      HasDerivAt (G B S) ((U B x + Vv S x) * G B S x) x ∧
      HasDerivAt (F s D A) (U B x * G B S x) x ∧
      HasDerivAt (W s B D A S) (U B x - (U B x + Vv S x) * W s B D A S x) x := by
  obtain ⟨bc,bz,bd⟩ := benefit_reg e ht
  obtain ⟨rp,rc,rd⟩ := strain_reg e ht
  have bm := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) T) bc (by rwa [interior_Icc])
  have bp (x) (hx : x ∈ Ioc 0 T) : 0 < B x := bz ▸ bm ⟨le_rfl,ht.1.le⟩ ⟨hx.1.le,hx.2⟩ hx.1
  have gp (x) (hx : x ∈ Ioc 0 T) : 0 < G B S x := div_pos (bp x hx) (rp x hx)
  have gz : G B S 0 = 0 := by simp [G,bz]
  refine ⟨?_,gz,?_,?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with hz|hp
    · subst x
      have anti := (strictAntiOn_of_deriv_neg (convex_Ioc (0:ℝ) T) rc (by rwa [interior_Ioc])).antitoneOn
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ)) (h := fun x => B x / R S T)
      · rw [gz]; exact tendsto_const_nhds
      · simpa [bz,gz] using (bc 0 hx).tendsto.div_const (R S T)
      all_goals
        filter_upwards [self_mem_nhdsWithin] with y hy
        rcases hy.1.eq_or_lt with hz|hp
        · subst y; simp [gz,bz]
        have py : y ∈ Ioc 0 T := ⟨hp,hy.2⟩
        first | exact (gp y py).le | exact div_le_div_of_nonneg_left (bp y py).le (rp T ⟨ht.1,le_rfl⟩) (anti py ⟨ht.1,le_rfl⟩ hy.2)
    · have px : x ∈ Ioc 0 T := ⟨hp,hx.2⟩
      apply (bc x hx).div _ (rp x px).ne'
      apply (rc x px).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with y hy hy' using ⟨hy',hy.2⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := (incentive e a ht).1 x hx
    refine ⟨gp x hx,div_nonneg lo (gp x hx).le,(div_le_one (gp x hx)).mpr hi,?_⟩
    have ha : 0 ≤ A x := by
      by_contra! neg
      simpa [Measure.dirac_apply_of_mem (show A x ∈ Iio 0 from neg)] using
        (a.1 x (typemem ht ⟨hx.1.le,hx.2⟩)).2
    simp [waste,mulCost,ENNReal.toReal_mul,ENNReal.toReal_ofReal (e.2.1 _ ha),W,F,G,R,hx.1.ne',div_eq_mul_inv]
    <;> ring
  · intro x hx
    have px : x ∈ Ioc 0 T := ⟨hx.1,hx.2.le⟩
    have hb := bp x px
    have hr := rp x px
    have b' := (differentiableAt_of_deriv_ne_zero (bd x hx).ne').hasDerivAt
    have r' := (differentiableAt_of_deriv_ne_zero (rd x hx).ne).hasDerivAt
    have g' : HasDerivAt (G B S) ((U B x + Vv S x) * G B S x) x := by
      convert b'.div r' hr.ne' using 1 <;> first | rfl | (unfold U Vv G; field_simp; ring)
    have f' : HasDerivAt (F s D A) (U B x * G B S x) x := by
      convert (primitive e a ht).2 x hx using 1
      unfold U G; field_simp
    refine ⟨div_pos (bd x hx) hb,div_pos (neg_pos.mpr (rd x hx)) hr,g',f',?_⟩
    convert f'.div g' (gp x px).ne' using 1 <;> first | rfl | (unfold W; field_simp [(gp x px).ne'] <;> ring)

private lemma elasB (x : ℝ) : benefitElasticity B x = x * U B x := by unfold benefitElasticity U; ring
private lemma elasS (x : ℝ) : strainElasticity S x = x * Vv S x := by unfold strainElasticity Vv R; ring
end WasteProof

open WasteProof

theorem solution (θbar : ℝ≥0∞) (s₁ s₂ : ℝ) (B₁ B₂ D₁ D₂ : ℝ → ℝ)
    (S₁ S₂ : ℝ → ℝ≥0∞)
    (h₁ : IsMultiplicativeEnv θbar s₁ B₁ D₁ S₁) (h₂ : IsMultiplicativeEnv θbar s₂ B₂ D₂ S₂)
    (A₁ A₂ : ℝ → ℝ)
    (hA₁ : IsSeparatingEqPure θbar (fun t => s₁ * B₁ t) (mulCost D₁ S₁) A₁)
    (hA₂ : IsSeparatingEqPure θbar (fun t => s₂ * B₂ t) (mulCost D₂ S₂) A₂)
    (θ' : ℝ) (hθ' : θ' ∈ posTypes θbar)
    (hβ : ∀ θ ∈ Ioo 0 θ', benefitElasticity B₁ θ ≤ benefitElasticity B₂ θ)
    (hσ : ∀ θ ∈ Ioo 0 θ', strainElasticity S₂ θ ≤ strainElasticity S₁ θ)
    (hstrict :
      0 < volume {θ | θ ∈ Ioo 0 θ' ∧ benefitElasticity B₁ θ < benefitElasticity B₂ θ} ∨
      0 < volume {θ | θ ∈ Ioo 0 θ' ∧ strainElasticity S₂ θ < strainElasticity S₁ θ}) :
    waste (fun t => s₁ * B₁ t) (mulCost D₁ S₁) A₁ θ' <
      waste (fun t => s₂ * B₂ t) (mulCost D₂ S₂) A₂ θ' := by
  let T := θ'
  obtain ⟨gc₁,gz₁,wp₁,der₁⟩ := model h₁ hA₁ hθ'
  obtain ⟨gc₂,gz₂,wp₂,der₂⟩ := model h₂ hA₂ hθ'
  let w := W s₁ B₁ D₁ A₁ S₁
  let g := G B₂ S₂
  let f := F s₂ D₂ A₂
  let H := fun x => f x - w x * g x
  have hc : ContinuousOn H (Icc 0 T) := by
    apply (primitive h₂ hA₂ hθ').1.sub
    intro x hx
    rcases hx.1.eq_or_lt with hz|hp
    · subst x
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ)) (h := g)
      · simp only [g,gz₂,mul_zero]; exact tendsto_const_nhds
      · simpa only [g,gz₂,mul_zero] using (gc₂ 0 hx).tendsto
      all_goals
        filter_upwards [self_mem_nhdsWithin] with y hy
        rcases hy.1.eq_or_lt with hz|hp
        · subst y; simp [g,gz₂]
        have py : y ∈ Ioc 0 T := ⟨hp,hy.2⟩
        have ww := wp₁ _ py
        have gg := (wp₂ _ py).1
        first | exact mul_nonneg ww.2.1 gg.le
              | exact mul_le_of_le_one_left gg.le ww.2.2.1
    · have px : x ∈ Ioc 0 T := ⟨hp,hx.2⟩
      have hn : Ioc 0 T ∈ 𝓝[Icc 0 T] x := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with y hy hy' using ⟨hy',hy.2⟩
      have wc := ((primitive h₁ hA₁ hθ').1 x hx).div (gc₁ x hx) (wp₁ x px).1.ne'
      exact wc.mul (gc₂ x hx)
  let delta := fun x => ((U B₂ x - U B₁ x) * (1 - w x) + (Vv S₁ x - Vv S₂ x) * w x) * g x
  have deq (x) (hx : x ∈ Ioo 0 T) : HasDerivAt H (delta x) x := by
    obtain ⟨_,_,_,_,dw⟩ := der₁ x hx
    obtain ⟨_,_,dg,df,_⟩ := der₂ x hx
    have eq : delta x = U B₂ x * G B₂ S₂ x -
        ((U B₁ x - (U B₁ x + Vv S₁ x) * w x) * g x +
        w x * ((U B₂ x + Vv S₂ x) * g x)) := by dsimp [delta,w,g]; ring
    rw [eq]
    exact df.sub (dw.mul dg)
  have hd (x) (hx : x ∈ Ioo 0 T) : ∃ d, 0 ≤ d ∧ HasDerivAt H d x := by
    obtain ⟨_,_,_,_,dw⟩ := der₁ x hx
    obtain ⟨_,_,dg,df,_⟩ := der₂ x hx
    have hb := hβ x hx
    have hs := hσ x hx
    simp only [elasB,elasS,mul_le_mul_iff_right₀ hx.1] at hb hs
    have px : x ∈ Ioc 0 T := ⟨hx.1,hx.2.le⟩
    have ww := wp₁ x px
    have gg := (wp₂ x px).1
    refine ⟨_,?_,df.sub (dw.mul dg)⟩
    have d := mul_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ww.2.2.1))
      (mul_nonneg (sub_nonneg.mpr hs) ww.2.1)) gg.le
    linarith only [d]
  have hm : MonotoneOn H (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc
    · rw [interior_Icc]; intro x hx; obtain ⟨_,_,h⟩ := hd x hx; exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx; obtain ⟨_,h,h'⟩ := hd x hx; rwa [h'.deriv]
  have ht : T ∈ Ioc 0 T := ⟨hθ'.1,le_rfl⟩
  rw [(wp₁ _ ht).2.2.2,(wp₂ _ ht).2.2.2]
  apply (lt_div_iff₀ (wp₂ _ ht).1).2
  change w T * g T < f T
  suffices H 0 < H T by simpa [H,f,g,gz₂,F,ht.1.ne',sub_pos] using this
  by_contra! he
  have zero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.le⟩
  have last : T ∈ Icc 0 T := ⟨ht.1.le,le_rfl⟩
  have flat (y) (hy : y ∈ Icc 0 T) : H y = H 0 :=
    le_antisymm ((hm hy last hy.2).trans he) (hm zero hy hy.1)
  have ex : ∃ x ∈ Ioo 0 T, benefitElasticity B₁ x < benefitElasticity B₂ x ∨ strainElasticity S₂ x < strainElasticity S₁ x := by
    rcases hstrict with h|h
    · obtain ⟨x,hx,hs⟩ := MeasureTheory.nonempty_of_measure_ne_zero h.ne'
      exact ⟨x,hx,Or.inl hs⟩
    · obtain ⟨x,hx,hs⟩ := MeasureTheory.nonempty_of_measure_ne_zero h.ne'
      exact ⟨x,hx,Or.inr hs⟩
  obtain ⟨x,hx,hs⟩ := ex
  have ev : H =ᶠ[𝓝 x] fun _ => H 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using flat y ⟨hy.1.le,hy.2.le⟩
  have dz := (deq x hx).unique ((hasDerivAt_const x (H 0)).congr_of_eventuallyEq ev)
  have px : x ∈ Ioc 0 T := ⟨hx.1,hx.2.le⟩
  have gx := (wp₁ x px).1
  have fc := (primitive h₁ hA₁ hθ').1
  have posF : StrictMonoOn (F s₁ D₁ A₁) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) fc
    rw [interior_Icc]; intro y hy
    obtain ⟨u,_,_,df,_⟩ := der₁ y hy
    rw [df.deriv]; exact mul_pos u (wp₁ y ⟨hy.1,hy.2.le⟩).1
  have posDiff : StrictMonoOn (fun y => G B₁ S₁ y - F s₁ D₁ A₁ y) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (gc₁.sub fc)
    rw [interior_Icc]; intro y hy
    obtain ⟨_,v,dg,df,_⟩ := der₁ y hy
    rw [(dg.sub df).deriv]
    linarith only [mul_pos v (wp₁ y ⟨hy.1,hy.2.le⟩).1]
  have xcc : x ∈ Icc 0 T := ⟨hx.1.le,hx.2.le⟩
  have fp := posF zero xcc hx.1
  have gap := posDiff zero xcc hx.1
  have fz : F s₁ D₁ A₁ 0 = 0 := by simp [F]
  simp only [fz,gz₁,sub_zero,sub_pos] at fp gap
  have wpos : 0 < w x := div_pos fp gx
  have wlt : w x < 1 := (div_lt_one gx).mpr gap
  have hb := hβ x hx
  have hr := hσ x hx
  simp only [elasB,elasS,mul_le_mul_iff_right₀ hx.1,mul_lt_mul_iff_right₀ hx.1] at hb hr hs
  apply (ne_of_gt (b := 0) (a := delta x) ?_) dz
  apply mul_pos _ (wp₂ x px).1
  rcases hs with hb'|hr'
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hb') (sub_pos.mpr wlt)) (mul_nonneg (sub_nonneg.mpr hr) wpos.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr wlt.le)) (mul_pos (sub_pos.mpr hr') wpos)
