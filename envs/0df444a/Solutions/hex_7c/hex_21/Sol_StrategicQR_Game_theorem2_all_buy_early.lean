-- Prove2me | solution 1 for StrategicQR.Game.theorem2_all_buy_early
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:12:31.737334+00:00
-- url     : https://prove2.me/submissions/ff5c8fcd-b405-45dd-a9a7-7a55c9f27476

import Mathlib
import Definitions.hex_ef.hex_e2.Def_StrategicQR_Game_Equilibrium

open StrategicQR
open StrategicQR.Game

/-- Theorem 2, last sentence (p. 20; proof part (iii), p. 21). Under MSLR and no rationing, for
`0 < α ≤ 1`, `vB < c₁ ≤ c₂ ≤ p` and condition (6), `(vM - p)/(v̄ - vB) ≥ (c₂ - c₁)/(c₂ - vB)`,
every rational expectations equilibrium `(q*_r, v*_r)` with quick response has `v*_r = v̄` (all
strategic consumers buy in the first period), and `q*_r` maximizes the myopic profit with quick
response `π_r^m` on `[0, ∞)`. -/
theorem solution (M : Model) (hmslr : MSLR M.f) (hNR : NoRationing M)
    {α c₁ c₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc₁ : M.vB < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₂p : c₂ ≤ M.p) (h6 : (c₂ - c₁) / (c₂ - M.vB) ≤ (M.vM - M.p) / (M.vhi - M.vB))
    {q v : ℝ} (heq : IsQREquilibrium M α c₁ c₂ q v) :
    v = M.vhi ∧ IsMaxOn (fun q' => qrProfit M 0 c₁ c₂ q' M.vhi) (Set.Ici 0) q := by
      have hvB := M.vB_pos
      have hpvM := M.p_lt_vM
      have hvhip := M.vhi_le_p
      have hvlo := M.vlo_ge
      have hlohi := M.vlo_lt_vhi
      have hfn := M.density.nonneg
      have hf0 := M.density.eq_zero_of_neg
      have hfi := M.density.integrable
      have hf1 := M.density.integral_eq_one
      have hfx := M.density.integrable_mul_id
      obtain ⟨hq0, hqmax, hBR⟩ := heq
      have hvI := hBR.1
      have hGb01 : ∀ t, 0 ≤ Gbar M t ∧ Gbar M t ≤ 1 := by
        intro t
        unfold Gbar
        exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      have hGzero : ∀ t, M.vhi ≤ t → Gbar M t = 0 := by
        intro t ht
        unfold Gbar
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
        simp
      have hv : v = M.vhi := by
        by_contra hne
        have hvlt : v < M.vhi := lt_of_le_of_ne hvI.2 hne
        have hvBv : M.vB < v := by linarith [hvI.1]
        have hv0 : 0 < v := by linarith
        have hp0 : 0 < M.p := by linarith
        have hc2 : 0 < c₂ := by linarith
        have hd : 0 < M.vhi - M.vlo := by linarith
        have hxiv : xi M α v = 1 - α * Gbar M v := rfl
        have hG01 := hGb01 v
        have hξ0 : 0 ≤ xi M α v := by
          have : α * Gbar M v ≤ 1 := mul_le_one₀ hα1 hG01.1 hG01.2
          rw [hxiv]; linarith
        have hξ1 : xi M α v ≤ 1 := by
          have : 0 ≤ α * Gbar M v := mul_nonneg hα0.le hG01.1
          rw [hxiv]; linarith
        have hsm_ge : v ≤ sm M v := le_max_right _ _
        have hsm_lt : sm M v < M.vhi := max_lt (by linarith) hvlt
        have hGlin : ∀ t, M.vlo ≤ t → t ≤ M.vhi → Gbar M t = (M.vhi - t) / (M.vhi - M.vlo) := by
          intro t h1 h2
          unfold Gbar
          rw [max_eq_right (div_nonneg (by linarith) hd.le), min_eq_right ((div_le_one hd).2 (by linarith))]
        have hK : ∀ t, v ≤ t → t * Gbar M t ≤ sm M v * Gbar M (sm M v) := by
          intro t ht
          rw [hGlin (sm M v) (by linarith [hvI.1, hsm_ge]) hsm_lt.le]
          rcases le_or_gt M.vhi t with h | h
          · rw [hGzero t h, mul_zero]
            exact mul_nonneg (by linarith) (div_nonneg (by linarith) hd.le)
          · rw [hGlin t (by linarith [hvI.1]) h.le, ← mul_div_assoc, ← mul_div_assoc]
            apply div_le_div_of_nonneg_right _ hd.le
            rcases le_total v (M.vhi / 2) with h2 | h2
            · have : sm M v = M.vhi / 2 := max_eq_left h2
              rw [this]; linarith [sq_nonneg (t - M.vhi / 2)]
            · have : sm M v = v := max_eq_right h2
              rw [this]; linarith [mul_nonneg (sub_nonneg.2 ht) (by linarith : (0:ℝ) ≤ t + v - M.vhi)]
        have hKpos : 0 < sm M v * Gbar M (sm M v) := by
          rw [hGlin (sm M v) (by linarith [hvI.1, hsm_ge]) hsm_lt.le]
          exact mul_pos (by linarith) (div_pos (by linarith) hd)
        have hK₀ : 0 < xi M α v + sm M v * Gbar M (sm M v) * α / M.vB := by
          have := div_pos (mul_pos hKpos hα0) hvB
          linarith
        have hA : ∀ g, 0 ≤ g → g ≤ 1 → ∀ x, |g * α * x| ≤ |x| := by
          intro g hg0 hg1 x
          rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_pos hα0]
          exact mul_le_of_le_one_left (abs_nonneg x) (mul_le_one₀ hg1 hα0.le hα1)
        have hne : ∀ x I, ((fun z : ℝ × ℝ => qrSaleRevenue M α c₂ x v z.1 I z.2) ''
            (Set.Icc 0 M.p ×ˢ Set.Ici 0)).Nonempty := fun x I =>
          Set.Nonempty.image _ ⟨(0, 0), Set.mk_mem_prod ⟨le_rfl, hp0.le⟩ (Set.mem_Ici.2 le_rfl)⟩
        have hub : ∀ x I, 0 ≤ I → ∀ y ∈ ((fun z : ℝ × ℝ => qrSaleRevenue M α c₂ x v z.1 I z.2) ''
            (Set.Icc 0 M.p ×ˢ Set.Ici 0)), y ≤ M.p * |x| + M.vB * I := by
          intro x I hI
          rintro y ⟨⟨s, q₂⟩, ⟨⟨hs0, hsp⟩, hq₂⟩, rfl⟩
          simp only [Set.mem_Ici] at hq₂
          have hpx : 0 ≤ M.p * |x| := mul_nonneg hp0.le (abs_nonneg x)
          have hvI' : 0 ≤ M.vB * I := mul_nonneg hvB.le hI
          have hc2q : 0 ≤ c₂ * q₂ := mul_nonneg hc2.le hq₂
          dsimp only
          unfold qrSaleRevenue
          split_ifs with h1 h2
          · have hm : min (Gbar M s * α * x) (I + q₂) ≤ |x| :=
              (min_le_left _ _).trans ((le_abs_self _).trans (hA _ (hGb01 s).1 (hGb01 s).2 x))
            have : s * min (Gbar M s * α * x) (I + q₂) ≤ M.p * |x| :=
              (mul_le_mul_of_nonneg_left hm hs0).trans (mul_le_mul_of_nonneg_right hsp (abs_nonneg x))
            linarith
          · have hm : min (Gbar M v * α * x) (I + q₂) ≤ |x| :=
              (min_le_left _ _).trans ((le_abs_self _).trans (hA _ (hGb01 v).1 (hGb01 v).2 x))
            have : s * min (Gbar M v * α * x) (I + q₂) ≤ M.p * |x| :=
              (mul_le_mul_of_nonneg_left hm hs0).trans (mul_le_mul_of_nonneg_right hsp (abs_nonneg x))
            linarith
          · rw [not_lt] at h2
            linarith [mul_nonneg (sub_nonneg.2 h2) hI, mul_nonneg (by linarith : (0:ℝ) ≤ c₂ - s) hq₂]
        have hbdd : ∀ x I, 0 ≤ I → BddAbove ((fun z : ℝ × ℝ => qrSaleRevenue M α c₂ x v z.1 I z.2) ''
            (Set.Icc 0 M.p ×ˢ Set.Ici 0)) := fun x I hI => ⟨_, hub x I hI⟩
        have hlow : ∀ x I, 0 ≤ I → M.vB * I ≤ qrOptSaleRevenue M α c₂ x v I := by
          intro x I hI
          unfold qrOptSaleRevenue
          apply le_csSup (hbdd x I hI)
          refine ⟨(M.vB, 0), Set.mk_mem_prod ⟨hvB.le, by linarith⟩ (Set.mem_Ici.2 le_rfl), ?_⟩
          simp [qrSaleRevenue, not_le.mpr hvBv]
        have hup : ∀ x I, 0 ≤ I → qrOptSaleRevenue M α c₂ x v I ≤ M.p * |x| + M.vB * I :=
          fun x I hI => csSup_le (hne x I) (hub x I hI)
        have hlip : ∀ x x' I I', 0 ≤ I → 0 ≤ I' → qrOptSaleRevenue M α c₂ x v I ≤
            qrOptSaleRevenue M α c₂ x' v I' + M.p * |x - x'| + c₂ * |I - I'| := by
          intro x x' I I' hI hI'
          unfold qrOptSaleRevenue
          apply csSup_le (hne x I)
          rintro y ⟨⟨s, q₂⟩, ⟨⟨hs0, hsp⟩, hq₂⟩, rfl⟩
          simp only [Set.mem_Ici] at hq₂
          have he0 : 0 ≤ max (I - I') 0 := le_max_right _ _
          have heI : I - I' ≤ max (I - I') 0 := le_max_left _ _
          have heabs : max (I - I') 0 ≤ |I - I'| := max_le (le_abs_self _) (abs_nonneg _)
          have hmem : qrSaleRevenue M α c₂ x' v s I' (q₂ + max (I - I') 0) ≤
              sSup ((fun z : ℝ × ℝ => qrSaleRevenue M α c₂ x' v z.1 I' z.2) ''
                (Set.Icc 0 M.p ×ˢ Set.Ici 0)) :=
            le_csSup (hbdd x' I' hI') ⟨(s, q₂ + max (I - I') 0),
              Set.mk_mem_prod ⟨hs0, hsp⟩ (Set.mem_Ici.2 (by linarith)), rfl⟩
          suffices qrSaleRevenue M α c₂ x v s I q₂ ≤ qrSaleRevenue M α c₂ x' v s I' (q₂ + max (I - I') 0)
              + M.p * |x - x'| + c₂ * |I - I'| by dsimp only; linarith
          have h4 : s * |x - x'| ≤ M.p * |x - x'| := mul_le_mul_of_nonneg_right hsp (abs_nonneg _)
          have h5 : c₂ * max (I - I') 0 ≤ c₂ * |I - I'| := mul_le_mul_of_nonneg_left heabs hc2.le
          have hcase : ∀ g, 0 ≤ g → g ≤ 1 → s * min (g * α * x) (I + q₂) - c₂ * q₂ ≤
              s * min (g * α * x') (I' + (q₂ + max (I - I') 0)) - c₂ * (q₂ + max (I - I') 0)
              + M.p * |x - x'| + c₂ * |I - I'| := by
            intro g hg0 hg1
            have h1 : |g * α * x - g * α * x'| ≤ |x - x'| := by
              rw [show g * α * x - g * α * x' = g * α * (x - x') by ring]; exact hA g hg0 hg1 _
            have h2 : min (g * α * x) (I + q₂) - |x - x'| ≤ min (g * α * x') (I' + (q₂ + max (I - I') 0)) := by
              apply le_min
              · have := min_le_left (g * α * x) (I + q₂)
                have := le_abs_self (g * α * x - g * α * x')
                linarith
              · have := min_le_right (g * α * x) (I + q₂)
                have := abs_nonneg (x - x')
                linarith
            have h3 := mul_le_mul_of_nonneg_left h2 hs0
            rw [mul_sub] at h3
            linarith
          unfold qrSaleRevenue
          split_ifs with h1 h2
          · exact hcase _ (hGb01 s).1 (hGb01 s).2
          · exact hcase _ (hGb01 v).1 (hGb01 v).2
          · have := mul_nonneg hs0 (by linarith : (0:ℝ) ≤ I' + max (I - I') 0 - I)
            have := mul_nonneg hp0.le (abs_nonneg (x - x'))
            linarith
        have hreg : ∀ x I J, 0 ≤ x → 0 ≤ J → J ≤ I →
            x * α * (sm M v * Gbar M (sm M v)) ≤ M.vB * I →
            qrOptSaleRevenue M α c₂ x v I ≤ qrOptSaleRevenue M α c₂ x v J + M.vB * (I - J) := by
          intro x I J hx hJ hJI hcond
          have hlJ := hlow x J hJ
          have hI : 0 ≤ I := le_trans hJ hJI
          have : qrOptSaleRevenue M α c₂ x v I ≤ M.vB * I := by
            unfold qrOptSaleRevenue
            apply csSup_le (hne x I)
            rintro y ⟨⟨s, q₂⟩, ⟨⟨hs0, hsp⟩, hq₂⟩, rfl⟩
            simp only [Set.mem_Ici] at hq₂
            dsimp only
            unfold qrSaleRevenue
            have hαx : 0 ≤ α * x := mul_nonneg hα0.le hx
            have hc2q : 0 ≤ c₂ * q₂ := mul_nonneg hc2.le hq₂
            split_ifs with h1 h2
            · have a1 : s * min (Gbar M s * α * x) (I + q₂) ≤ s * (Gbar M s * α * x) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hs0
              have a2 := mul_le_mul_of_nonneg_right (hK s h1) hαx
              linarith
            · have a1 : s * min (Gbar M v * α * x) (I + q₂) ≤ s * (Gbar M v * α * x) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hs0
              have a2 : s * Gbar M v ≤ v * Gbar M v :=
                mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp h1)) (hGb01 v).1
              have a3 := mul_le_mul_of_nonneg_right (a2.trans (hK v le_rfl)) hαx
              linarith
            · rw [not_lt] at h2
              linarith [mul_nonneg (sub_nonneg.2 h2) hI, mul_nonneg (by linarith : (0:ℝ) ≤ c₂ - s) hq₂]
          linarith
        have hmaxid : ∀ b c : ℝ, max (b - c) 0 - max (c - b) 0 = b - c := by
          intro b c
          rcases le_total c b with h | h
          · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
          · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
        obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ → ℝ, ∀ q' x, V q' x = M.p * (xi M α v * x) - c₂ * max (xi M α v * x - q') 0 - c₁ * q' +
            qrOptSaleRevenue M α c₂ x v (max (q' - xi M α v * x) 0) := ⟨_, fun _ _ => rfl⟩
        have hVdef : ∀ q', qrProfit M α c₁ c₂ q' v = ∫ x, V q' x * M.f x := by
          intro q'; simp only [hV]; rfl
        have hξabs : |xi M α v| ≤ 1 := by rw [abs_of_nonneg hξ0]; exact hξ1
        have hcont : ∀ q', Continuous (fun x => qrOptSaleRevenue M α c₂ x v (max (q' - xi M α v * x) 0)) := by
          intro q'
          apply (LipschitzWith.of_dist_le' (K := M.p + c₂ * |xi M α v|) _).continuous
          intro x y
          rw [Real.dist_eq, Real.dist_eq]
          have hIx := le_max_right (q' - xi M α v * x) 0
          have hIy := le_max_right (q' - xi M α v * y) 0
          have h1 := hlip x y _ _ hIx hIy
          have h2 := hlip y x _ _ hIy hIx
          rw [abs_sub_comm y x, abs_sub_comm (max (q' - xi M α v * y) 0)] at h2
          have h3 : |max (q' - xi M α v * x) 0 - max (q' - xi M α v * y) 0| ≤ |xi M α v| * |x - y| := by
            refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
            rw [show q' - xi M α v * x - (q' - xi M α v * y) = xi M α v * (y - x) by ring, abs_mul,
              abs_sub_comm]
          have h4 := mul_le_mul_of_nonneg_left h3 hc2.le
          rw [abs_sub_le_iff]
          constructor <;> linarith
        have hVcont : ∀ q', Continuous (V q') := by
          intro q'
          have := hcont q'
          rw [show V q' = fun x => M.p * (xi M α v * x) - c₂ * max (xi M α v * x - q') 0 - c₁ * q' +
            qrOptSaleRevenue M α c₂ x v (max (q' - xi M α v * x) 0) from funext (hV q')]
          fun_prop
        have hVbd : ∀ q' x, |V q' x| ≤ (c₂ + c₁ + M.vB) * |q'| + (2 * M.p + c₂ + M.vB) * |x| := by
          intro q' x
          simp only [hV]
          have hax : |xi M α v * x| ≤ |x| := by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg x) hξabs
          have ha := abs_le.1 hax
          have hq := abs_le.1 (le_refl |q'|)
          have hN0 := le_max_right (xi M α v * x - q') 0
          have hN1 : max (xi M α v * x - q') 0 ≤ |x| + |q'| := max_le (by linarith) (by positivity)
          have hI0 := le_max_right (q' - xi M α v * x) 0
          have hI1 : max (q' - xi M α v * x) 0 ≤ |q'| + |x| := max_le (by linarith) (by positivity)
          have hW0 := hlow x _ hI0
          have hW1 := hup x _ hI0
          have e1 := mul_le_mul_of_nonneg_left ha.2 hp0.le
          have e2 := mul_le_mul_of_nonneg_left ha.1 hp0.le
          have e3 := mul_le_mul_of_nonneg_left hN1 hc2.le
          have e4 := mul_nonneg hc2.le hN0
          have e5 := mul_le_mul_of_nonneg_left hI1 hvB.le
          have e6 := mul_nonneg hvB.le hI0
          have e7 := mul_le_mul_of_nonneg_left hq.2 (by linarith : (0:ℝ) ≤ c₁)
          have e8 := mul_le_mul_of_nonneg_left hq.1 (by linarith : (0:ℝ) ≤ c₁)
          have e9 := mul_nonneg hp0.le (abs_nonneg x)
          have e10 := mul_nonneg hc2.le (abs_nonneg q')
          have e11 := mul_nonneg hvB.le (abs_nonneg q')
          have e12 := mul_nonneg hc2.le (abs_nonneg x)
          have e13 := mul_nonneg hvB.le (abs_nonneg x)
          rw [abs_le]; constructor <;> linarith
        have hint : ∀ q', MeasureTheory.Integrable (fun x => V q' x * M.f x) := by
          intro q'
          refine MeasureTheory.Integrable.mono' ((hfi.const_mul ((c₂ + c₁ + M.vB) * |q'|)).add
            (hfx.abs.const_mul (2 * M.p + c₂ + M.vB)))
            ((hVcont q').aestronglyMeasurable.mul hfi.aestronglyMeasurable)
            (Filter.Eventually.of_forall (fun x => ?_))
          simp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfn x), abs_mul, abs_of_nonneg (hfn x)]
          have := mul_le_mul_of_nonneg_right (hVbd q' x) (hfn x)
          linarith
        have hAb : ∀ q' ε x, 0 ≤ ε → V q' x - V (q' - ε) x ≤ ε * (c₂ - c₁) := by
          intro q' ε x hε
          simp only [hV]
          have hI₁ := le_max_right (q' - xi M α v * x) 0
          have hI₂ := le_max_right (q' - ε - xi M α v * x) 0
          have h := hlip x x _ _ hI₁ hI₂
          rw [sub_self, abs_zero, mul_zero, add_zero] at h
          have hmono : max (q' - ε - xi M α v * x) 0 ≤ max (q' - xi M α v * x) 0 :=
            max_le_max_right 0 (sub_le_sub_right (sub_le_self q' hε) _)
          rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at h
          have e1 : c₂ * max (q' - xi M α v * x) 0 - c₂ * max (xi M α v * x - q') 0 =
              c₂ * (q' - xi M α v * x) := by rw [← mul_sub, hmaxid]
          have e2 : c₂ * max (q' - ε - xi M α v * x) 0 - c₂ * max (xi M α v * x - (q' - ε)) 0 =
              c₂ * (q' - ε - xi M α v * x) := by rw [← mul_sub, hmaxid]
          linarith
        have hBb : ∀ ε x, 0 ≤ x → 0 < ε → ε ≤ q →
            x * (xi M α v + sm M v * Gbar M (sm M v) * α / M.vB) ≤ q - ε →
            V q x - V (q - ε) x ≤ ε * (M.vB - c₁) := by
          intro ε x hx hε hεq hxK
          simp only [hV]
          have ht : sm M v * Gbar M (sm M v) * α / M.vB * M.vB = sm M v * Gbar M (sm M v) * α :=
            div_mul_cancel₀ _ hvB.ne'
          have htn : 0 ≤ sm M v * Gbar M (sm M v) * α / M.vB := (div_pos (mul_pos hKpos hα0) hvB).le
          generalize sm M v * Gbar M (sm M v) * α / M.vB = t at hxK htn ht
          have hxt := mul_nonneg hx htn
          have hξx : xi M α v * x ≤ q - ε := by linarith
          have hcond : x * α * (sm M v * Gbar M (sm M v)) ≤ M.vB * (q - xi M α v * x) := by
            have := mul_le_mul_of_nonneg_left hxK hvB.le
            have h2 := congrArg (x * ·) ht
            have h3 := mul_le_mul_of_nonneg_left hε.le hvB.le
            linarith
          rw [max_eq_right (by linarith : xi M α v * x - q ≤ 0),
            max_eq_right (by linarith : xi M α v * x - (q - ε) ≤ 0),
            max_eq_left (by linarith : (0:ℝ) ≤ q - xi M α v * x),
            max_eq_left (by linarith : (0:ℝ) ≤ q - ε - xi M α v * x)]
          have := hreg x (q - xi M α v * x) (q - ε - xi M α v * x) hx (by linarith) (by linarith) hcond
          linarith
        have hr0 : 0 ≤ (c₂ - c₁) / (c₂ - M.vB) := div_nonneg (by linarith) (by linarith)
        have hmainb : ∀ b, 0 ≤ b → b * (xi M α v + sm M v * Gbar M (sm M v) * α / M.vB) < q →
            ∫ x in Set.Icc 0 b, M.f x ≤ (c₂ - c₁) / (c₂ - M.vB) := by
          intro b hb hbq
          have hbK := mul_nonneg hb hK₀.le
          obtain ⟨ε, hεdef⟩ : ∃ ε, ε = q - b * (xi M α v + sm M v * Gbar M (sm M v) * α / M.vB) :=
            ⟨_, rfl⟩
          have hε0 : 0 < ε := by linarith
          have hεq : ε ≤ q := by linarith
          have hle : qrProfit M α c₁ c₂ (q - ε) v ≤ qrProfit M α c₁ c₂ q v :=
            hqmax (show q - ε ∈ Set.Ici (0:ℝ) from Set.mem_Ici.2 (by linarith))
          rw [hVdef, hVdef] at hle
          have hdiff := MeasureTheory.integral_sub (hint q) (hint (q - ε))
          have hRint : MeasureTheory.Integrable (fun x => ε * (c₂ - c₁) * M.f x -
              ε * (c₂ - M.vB) * (Set.Icc 0 b).indicator M.f x) :=
            (hfi.const_mul _).sub ((hfi.indicator measurableSet_Icc).const_mul _)
          have hpt : ∀ x, V q x * M.f x - V (q - ε) x * M.f x ≤
              ε * (c₂ - c₁) * M.f x - ε * (c₂ - M.vB) * (Set.Icc 0 b).indicator M.f x := by
            intro x
            by_cases hx : x ∈ Set.Icc 0 b
            · rw [Set.indicator_of_mem hx]
              have h1 := mul_le_mul_of_nonneg_right hx.2 hK₀.le
              have h2 := hBb ε x hx.1 hε0 hεq (by linarith)
              have h3 := mul_le_mul_of_nonneg_right h2 (hfn x)
              linarith
            · rw [Set.indicator_of_notMem hx]
              have := mul_le_mul_of_nonneg_right (hAb q ε x hε0.le) (hfn x)
              linarith
          have hmono : ∫ x, (V q x * M.f x - V (q - ε) x * M.f x) ≤
              ∫ x, (ε * (c₂ - c₁) * M.f x - ε * (c₂ - M.vB) * (Set.Icc 0 b).indicator M.f x) :=
            MeasureTheory.integral_mono ((hint q).sub (hint (q - ε))) hRint hpt
          rw [MeasureTheory.integral_sub (hfi.const_mul _) ((hfi.indicator measurableSet_Icc).const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_indicator measurableSet_Icc, hf1] at hmono
          have h7 : ε * ((∫ x in Set.Icc 0 b, M.f x) * (c₂ - M.vB)) ≤ ε * (c₂ - c₁) := by linarith
          rw [le_div_iff₀ (by linarith)]
          exact le_of_mul_le_mul_left h7 hε0
        have hΦ : ∀ b, 0 ≤ b → b * (xi M α v + sm M v * Gbar M (sm M v) * α / M.vB) < q →
            ∫ x in (0:ℝ)..b, M.f x ≤ (c₂ - c₁) / (c₂ - M.vB) := by
          intro b hb hbq
          rw [intervalIntegral.integral_of_le hb, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          exact hmainb b hb hbq
        have hfrac : ∀ x, 0 ≤ x → fillFrac M α q v x ≤ 1 := by
          intro x hx
          unfold fillFrac
          split_ifs with h
          · exact le_rfl
          · rw [not_le] at h
            have h1 : 0 ≤ 1 - xi M α v := by
              rw [hxiv]; have := mul_nonneg hα0.le hG01.1; linarith
            exact div_le_one_of_le₀ h.le (mul_nonneg h1 hx)
        have hDdef : Dl M α q v = q / (xi M α v + sm M v * Gbar M (sm M v) * α / M.vB) := rfl
        have hD0 : 0 ≤ Dl M α q v := by rw [hDdef]; exact div_nonneg (Set.mem_Ici.1 hq0) hK₀.le
        have hfill : fillProb M α q v ≤ ∫ x in (0:ℝ)..(Dl M α q v), M.f x := by
          rw [intervalIntegral.integral_of_le hD0, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
          unfold fillProb
          by_cases hI : MeasureTheory.IntegrableOn (fun x => fillFrac M α q v x * M.f x)
              (Set.Ico 0 (Dl M α q v))
          · apply MeasureTheory.setIntegral_mono_on hI hfi.integrableOn measurableSet_Ico
            intro x hx
            exact mul_le_of_le_one_left (hfn x) (hfrac x hx.1)
          · rw [MeasureTheory.integral_undef hI]
            exact MeasureTheory.setIntegral_nonneg measurableSet_Ico (fun x _ => hfn x)
        have hPr : ∫ x in (0:ℝ)..(Dl M α q v), M.f x ≤ (c₂ - c₁) / (c₂ - M.vB) := by
          rcases eq_or_lt_of_le (Set.mem_Ici.1 hq0) with h | h
          · have : Dl M α q v = 0 := by rw [hDdef, ← h, zero_div]
            rw [this, intervalIntegral.integral_same]; exact hr0
          · have hDpos : 0 < Dl M α q v := by rw [hDdef]; exact div_pos h hK₀
            have hc := (intervalIntegral.continuous_primitive
              (fun a b => hfi.intervalIntegrable) 0).continuousAt (x := Dl M α q v)
            apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (Dl M α q v))))
            filter_upwards [Ioo_mem_nhdsLT hDpos] with b hb
            apply hΦ b hb.1.le
            have := hb.2
            rw [hDdef, lt_div_iff₀ hK₀] at this
            exact this
        have hw := hBR.2.2 hvlt
        unfold waitSurplus at hw
        have hP := hfill.trans hPr
        have h6' := (le_div_iff₀ (by linarith : (0:ℝ) < M.vhi - M.vB)).1 h6
        rcases le_or_gt (fillProb M α q v) 0 with h | h
        · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ v - M.vB) h
          linarith
        · have h1 := mul_lt_mul_of_pos_right (by linarith : v - M.vB < M.vhi - M.vB) h
          have h2 := mul_le_mul_of_nonneg_left hP (by linarith : (0:ℝ) ≤ M.vhi - M.vB)
          linarith
      refine ⟨hv, ?_⟩
      subst hv
      have hsame : ∀ q', qrProfit M α c₁ c₂ q' M.vhi = qrProfit M 0 c₁ c₂ q' M.vhi := by
        intro q'
        have hxi : ∀ a, xi M a M.vhi = 1 := by
          intro a; unfold xi; rw [hGzero _ le_rfl]; simp
        have hR : ∀ D s I q₂, qrSaleRevenue M α c₂ D M.vhi s I q₂ = qrSaleRevenue M 0 c₂ D M.vhi s I q₂ := by
          intro D s I q₂
          unfold qrSaleRevenue
          split_ifs with h1 h2
          · rw [hGzero _ h1]; simp
          · rw [hGzero _ le_rfl]; simp
          · rfl
        simp only [qrProfit, qrOptSaleRevenue, hxi, hR]
      intro q' hq'
      have := hqmax hq'
      simp only [hsame] at this ⊢
      exact this
