-- Prove2me | solution 1 for ScreeningFrontiers.se_frontier_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:37.545482+00:00
-- url     : https://prove2.me/submissions/99a0218e-67db-45cd-8a82-9e0c27039608

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers

theorem sfc_ratio_ineq (tl th t α : ℝ) (a b c a' b' c' : ℝ → ℝ)
    (hb : ∀ u ∈ Icc tl th, 0 < b u)
    (ha' : ∀ u ∈ Icc tl th, HasDerivWithinAt a (a' u) (Icc tl th) u)
    (hb' : ∀ u ∈ Icc tl th, HasDerivWithinAt b (b' u) (Icc tl th) u)
    (hc' : ∀ u ∈ Icc tl th, HasDerivWithinAt c (c' u) (Icc tl th) u)
    (h1 : ∀ u ∈ Ioo tl th, a' u * b u ≤ b' u * a u)
    (h2 : ∀ u ∈ Ioo tl th, b' u * c u ≤ c' u * b u)
    (hα : α ≤ 1) (ht : t ∈ Icc tl th) (heq : (1 - α) * a t + α * b t = c t) :
    ∀ s ∈ Icc tl th, t ≤ s → (1 - α) * a s + α * b s ≤ c s := by
  intro s hs hts
  have hP : MonotoneOn (fun u => c u / b u) (Icc tl th) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc tl th)
      (f' := fun u => (c' u * b u - c u * b' u) / b u ^ 2) ?_ ?_ ?_
    · intro u hu
      exact ((hc' u hu).continuousWithinAt).div ((hb' u hu).continuousWithinAt) (hb u hu).ne'
    · intro u hu
      rw [interior_Icc] at hu ⊢
      have hu' := Ioo_subset_Icc_self hu
      exact ((hc' u hu').div (hb' u hu') (hb u hu').ne').mono Ioo_subset_Icc_self
    · intro u hu
      rw [interior_Icc] at hu
      have := h2 u hu
      exact div_nonneg (by linarith) (sq_nonneg _)
  have hQ : AntitoneOn (fun u => a u / b u) (Icc tl th) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tl th)
      (f' := fun u => (a' u * b u - a u * b' u) / b u ^ 2) ?_ ?_ ?_
    · intro u hu
      exact ((ha' u hu).continuousWithinAt).div ((hb' u hu).continuousWithinAt) (hb u hu).ne'
    · intro u hu
      rw [interior_Icc] at hu ⊢
      have hu' := Ioo_subset_Icc_self hu
      exact ((ha' u hu').div (hb' u hu') (hb u hu').ne').mono Ioo_subset_Icc_self
    · intro u hu
      rw [interior_Icc] at hu
      have := h1 u hu
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have e1 := hP ht hs hts
  have e2 := hQ ht hs hts
  simp only at e1 e2
  have hbt := hb t ht
  have hbs := hb s hs
  have e3 : c t / b t = (1 - α) * (a t / b t) + α := by
    rw [← heq]; field_simp
  have key : (1 - α) * (a s / b s) + α ≤ c s / b s := by
    have := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ 1 - α)
    linarith
  have e4 : (1 - α) * a s + α * b s = ((1 - α) * (a s / b s) + α) * b s := by
    field_simp
  rw [e4]
  calc ((1 - α) * (a s / b s) + α) * b s ≤ (c s / b s) * b s :=
        mul_le_mul_of_nonneg_right key hbs.le
    _ = c s := by field_simp

theorem sfc_pair_value {X : Type*} [MeasurableSpace X] (f : X → ℝ) (hf : StronglyMeasurable f)
    (y y' : X) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫ w, f w ∂(pairLottery y y' α) = (1 - α) * f y + α * f y' := by
  unfold pairLottery
  have hi : ∀ z : X, Integrable f (Measure.dirac z) := fun z =>
    integrable_dirac' hf (by simp)
  rw [integral_add_measure ((hi y).smul_measure ENNReal.ofReal_ne_top)
    ((hi y').smul_measure ENNReal.ofReal_ne_top)]
  rw [integral_smul_measure, integral_smul_measure, integral_dirac' f y hf,
    integral_dirac' f y' hf, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  simp [smul_eq_mul]

theorem solution {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt) (Xs : Set X)
    (hXs : IsSEFrontier v vt o tl th Xs) (x : X) (t : ℝ) (ht : t ∈ Ioo tl th) :
    ∃ a ∈ adjLotteries (surplusLE v tl th) (insert o Xs), lotteryValue v a t = v x t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s := by
  obtain ⟨htlh, -, hvo, hcont, -, hder, -⟩ := hM
  obtain ⟨hpos, hcpt, hdom, S, ξ, hXsS, hchain⟩ := hXs
  have htI : t ∈ Icc tl th := Ioo_subset_Icc_self ht
  have hposI : ∀ w, w ≠ o → ∀ u ∈ Ioo tl th, 0 < v w u :=
    fun w hw u hu => hpos w hw u (Ioo_subset_Icc_self hu)
  have hcw : ∀ s ∈ Icc tl th, Continuous (fun w => v w s) := by
    intro s hs
    exact hcont.comp_continuous (continuous_id.prodMk continuous_const)
      (fun w => ⟨mem_univ _, hs⟩)
  have hval : ∀ y y' : X, ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ s ∈ Icc tl th,
      lotteryValue v (pairLottery y y' α) s = (1 - α) * v y s + α * v y' s := by
    intro y y' α h0 h1 s hs
    exact sfc_pair_value (fun w => v w s) (hcw s hs).stronglyMeasurable y y' α h0 h1
  have hvto : ∀ u ∈ Ioo tl th, vt o u = 0 := by
    intro u hu
    have h1 : HasDerivAt (v o) (vt o u) u :=
      (hder o u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have hfun : v o = fun _ => (0:ℝ) := funext hvo
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_const u 0)
  have hchainY : ∀ w ∈ insert o Xs, ∀ w' ∈ insert o Xs, w ≠ w' →
      (surplusLT v tl th w w' ∧
        (w ≠ o → ∀ u ∈ Ioo tl th, vt w u / v w u < vt w' u / v w' u)) ∨
      (surplusLT v tl th w' w ∧
        (w' ≠ o → ∀ u ∈ Ioo tl th, vt w' u / v w' u < vt w u / v w u)) := by
    intro w hw w' hw' hne
    by_cases hwo : w = o
    · left
      refine ⟨fun u hu => ?_, fun h => absurd hwo h⟩
      rw [hwo, hvo]
      exact hposI w' (fun h => hne (hwo.trans h.symm)) u hu
    by_cases hw'o : w' = o
    · right
      refine ⟨fun u hu => ?_, fun h => absurd hw'o h⟩
      rw [hw'o, hvo]
      exact hposI w hwo u hu
    have hwX : w ∈ Xs := hw.resolve_left hwo
    have hw'X : w' ∈ Xs := hw'.resolve_left hw'o
    rw [hXsS] at hwX hw'X
    obtain ⟨s1, hs1, rfl⟩ := hwX
    obtain ⟨s2, hs2, rfl⟩ := hw'X
    rcases lt_trichotomy s1 s2 with h | h | h
    · obtain ⟨hlt, hel⟩ := hchain s1 hs1 s2 hs2 h
      left
      refine ⟨hlt, fun _ => ?_⟩
      rcases hel with ⟨h1, _⟩ | ⟨_, _, h3⟩
      · exact absurd h1 hwo
      · exact h3
    · exact absurd (congrArg ξ h) hne
    · obtain ⟨hlt, hel⟩ := hchain s2 hs2 s1 hs1 h
      right
      refine ⟨hlt, fun _ => ?_⟩
      rcases hel with ⟨h1, _⟩ | ⟨_, _, h3⟩
      · exact absurd h1 hw'o
      · exact h3
  have hinj : ∀ w ∈ insert o Xs, ∀ w' ∈ insert o Xs, v w t = v w' t → w = w' := by
    intro w hw w' hw' heq
    by_contra hne
    rcases hchainY w hw w' hw' hne with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := h1 t ht; linarith
    · have := h1 t ht; linarith
  have hord : ∀ w ∈ insert o Xs, ∀ w' ∈ insert o Xs, v w t < v w' t →
      surplusLE v tl th w w' ∧
        (w ≠ o → ∀ u ∈ Ioo tl th, vt w u / v w u < vt w' u / v w' u) := by
    intro w hw w' hw' hlt
    have hne : w ≠ w' := by rintro rfl; exact lt_irrefl _ hlt
    rcases hchainY w hw w' hw' hne with ⟨h1, h2⟩ | ⟨h1, _⟩
    · refine ⟨?_, h2⟩
      intro u hu
      have hcl : u ∈ closure (Ioo tl th) := by rw [closure_Ioo htlh.ne]; exact hu
      have hnb : (nhdsWithin u (Ioo tl th)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have c1 : Filter.Tendsto (v w) (nhdsWithin u (Ioo tl th)) (nhds (v w u)) :=
        ((hder w u hu).continuousWithinAt.mono Ioo_subset_Icc_self).tendsto
      have c2 : Filter.Tendsto (v w') (nhdsWithin u (Ioo tl th)) (nhds (v w' u)) :=
        ((hder w' u hu).continuousWithinAt.mono Ioo_subset_Icc_self).tendsto
      exact le_of_tendsto_of_tendsto c1 c2
        (Filter.eventually_of_mem self_mem_nhdsWithin (fun r hr => (h1 r hr).le))
    · have := h1 t ht; linarith
  by_cases hxo : x = o
  · refine ⟨pairLottery o o 1, ⟨o, o, 1, ⟨mem_insert _ _, mem_insert _ _, fun u _ => le_rfl, ?_⟩,
      ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_, ?_⟩
    · intro w hw h1 h2
      left
      exact hinj w hw o (mem_insert _ _) (le_antisymm (h2 t htI) (h1 t htI))
    · rw [hval o o 1 zero_le_one le_rfl t htI, hxo]; ring
    · intro s hs _
      rw [hval o o 1 zero_le_one le_rfl s hs, hxo]; linarith
  have hz : 0 < v x t := hpos x hxo t htI
  obtain ⟨yd, hydY, hydo, hydz, hydL⟩ : ∃ yd ∈ insert o Xs, yd ≠ o ∧ v x t ≤ v yd t ∧
      ∀ u ∈ Ioo tl th, vt yd u / v yd u ≤ vt x u / v x u := by
    by_cases hxY : x ∈ Xs
    · exact ⟨x, mem_insert_of_mem _ hxY, hxo, le_rfl, fun u _ => le_rfl⟩
    · obtain ⟨y, hy, hsl, hel⟩ := hdom x hxY hxo
      have hyo : y ≠ o := by
        intro hyo
        have := hsl t htI
        rw [hyo, hvo] at this
        linarith
      rcases hel with h | ⟨_, h⟩
      · exact absurd h hyo
      · exact ⟨y, mem_insert_of_mem _ hy, hyo, hsl t htI,
          fun u hu => h u (Ioo_subset_Icc_self hu)⟩
  have hYc : IsCompact (insert o Xs) := hcpt.insert o
  have hct := hcw t htI
  have hUc : IsCompact (insert o Xs ∩ {w | v x t ≤ v w t}) :=
    hYc.inter_right (isClosed_le continuous_const hct)
  obtain ⟨yp, hypU, hypmin⟩ := hUc.exists_isMinOn ⟨yd, hydY, hydz⟩ hct.continuousOn
  have hypY : yp ∈ insert o Xs := hypU.1
  have hypz : v x t ≤ v yp t := hypU.2
  have hypm : ∀ w ∈ insert o Xs, v x t ≤ v w t → v yp t ≤ v w t :=
    fun w hw hwz => isMinOn_iff.mp hypmin w ⟨hw, hwz⟩
  have hypo : yp ≠ o := by
    intro h
    rw [h, hvo] at hypz
    linarith
  have hypL : ∀ u ∈ Ioo tl th, vt yp u / v yp u ≤ vt x u / v x u := by
    by_cases hpd : yp = yd
    · rw [hpd]; exact hydL
    · have hlt : v yp t < v yd t :=
        lt_of_le_of_ne (hypm yd hydY hydz) (fun h => hpd (hinj _ hypY _ hydY h))
      have := (hord yp hypY yd hydY hlt).2 hypo
      intro u hu
      exact (this u hu).le.trans (hydL u hu)
  have h2 : ∀ u ∈ Ioo tl th, vt yp u * v x u ≤ vt x u * v yp u := fun u hu =>
    (div_le_div_iff₀ (hposI yp hypo u hu) (hposI x hxo u hu)).mp (hypL u hu)
  rcases eq_or_lt_of_le hypz with hEq | hLt
  · refine ⟨pairLottery yp yp 1, ⟨yp, yp, 1, ⟨hypY, hypY, fun u _ => le_rfl, ?_⟩,
      ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_, ?_⟩
    · intro w hw h1 h2
      left
      exact hinj w hw yp hypY (le_antisymm (h2 t htI) (h1 t htI))
    · rw [hval yp yp 1 zero_le_one le_rfl t htI, hEq]; ring
    · intro s hs hts
      rw [hval yp yp 1 zero_le_one le_rfl s hs]
      exact sfc_ratio_ineq tl th t 1 (v yp) (v yp) (v x) (vt yp) (vt yp) (vt x)
        (fun u hu => hpos yp hypo u hu) (hder yp) (hder yp) (hder x)
        (fun u _ => le_rfl) h2 le_rfl htI (by rw [hEq]; ring) s hs hts
  have hDc : IsCompact (insert o Xs ∩ {w | v w t ≤ v x t}) :=
    hYc.inter_right (isClosed_le hct continuous_const)
  have hoD : o ∈ insert o Xs ∩ {w | v w t ≤ v x t} :=
    ⟨mem_insert _ _, by show v o t ≤ v x t; rw [hvo]; exact hz.le⟩
  obtain ⟨ym, hymD, hymmax⟩ := hDc.exists_isMaxOn ⟨o, hoD⟩ hct.continuousOn
  have hymY : ym ∈ insert o Xs := hymD.1
  have hymm : ∀ w ∈ insert o Xs, v w t ≤ v x t → v w t ≤ v ym t :=
    fun w hw h => isMaxOn_iff.mp hymmax w ⟨hw, h⟩
  have hymlt : v ym t < v x t := by
    rcases eq_or_lt_of_le (show v ym t ≤ v x t from hymD.2) with h | h
    · have := hypm ym hymY h.ge; linarith
    · exact h
  have hgap : v ym t < v yp t := hymlt.trans hLt
  obtain ⟨hsle, hymL⟩ := hord ym hymY yp hypY hgap
  have hden : 0 < v yp t - v ym t := by linarith
  have hdne : v yp t - v ym t ≠ 0 := hden.ne'
  set α := (v x t - v ym t) / (v yp t - v ym t) with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hαeq : (1 - α) * v ym t + α * v yp t = v x t := by
    rw [hα]; field_simp; ring
  refine ⟨pairLottery ym yp α, ⟨ym, yp, α, ⟨hymY, hypY, hsle, ?_⟩, ⟨hα0, hα1⟩, rfl⟩, ?_, ?_⟩
  · intro w hw h1 h2
    have a1 := h1 t htI
    have a2 := h2 t htI
    by_cases hwz : v w t ≤ v x t
    · left; exact hinj w hw ym hymY (le_antisymm (hymm w hw hwz) a1)
    · right; exact hinj w hw yp hypY (le_antisymm a2 (hypm w hw (not_le.mp hwz).le))
  · rw [hval ym yp α hα0 hα1 t htI]; exact hαeq
  · intro s hs hts
    rw [hval ym yp α hα0 hα1 s hs]
    refine sfc_ratio_ineq tl th t α (v ym) (v yp) (v x) (vt ym) (vt yp) (vt x)
      (fun u hu => hpos yp hypo u hu) (hder ym) (hder yp) (hder x) ?_ h2
      hα1 htI hαeq s hs hts
    intro u hu
    by_cases hymo : ym = o
    · rw [hymo, hvo, hvto u hu]; simp
    · exact (div_le_div_iff₀ (hposI ym hymo u hu) (hposI yp hypo u hu)).mp ((hymL hymo u hu).le)
