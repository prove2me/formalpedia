-- Prove2me | solution 1 for StrategicQR.Game.theorem1_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:12:09.177854+00:00
-- url     : https://prove2.me/submissions/ceaba6c0-e9fb-4e3a-ac20-3bf525ca18bc

import Mathlib
import Definitions.hex_ef.hex_e2.Def_StrategicQR_Game_Equilibrium

open StrategicQR
open StrategicQR.Game

/-- Theorem 1, comparison part (p. 16; proof part (ii), p. 17). Under MSLR and no rationing, for
`0 < α ≤ 1` and `vB < c < p`, every rational expectations equilibrium `(q*, v*)` and every
maximizer `q^m` of the myopic profit `π^m` satisfy `q* ≤ q^m` and `π* = π(q*, v*) ≤ π^m(q^m)`. -/
theorem solution (M : Model) (hmslr : MSLR M.f) (hNR : NoRationing M) {α c : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : M.vB < c) (hcp : c < M.p) {q v qm : ℝ}
    (heq : IsEquilibrium M α c q v) (hqm : qm ∈ Set.Ici (0 : ℝ))
    (hmax : IsMaxOn (fun q' => profit M 0 c q' M.vhi) (Set.Ici 0) qm) :
    q ≤ qm ∧ profit M α c q v ≤ profit M 0 c qm M.vhi := by
      open MeasureTheory in
      (
        have hvBp : M.vB < M.p := by
          have := M.vlo_ge; have := M.p_lt_vM; have := M.vlo_lt_vhi; have := M.vhi_le_p; linarith
        have hvBlo : M.vB < M.vlo := by have := M.vlo_ge; have := M.p_lt_vM; linarith
        have hvB0 := M.vB_pos
        have hden : 0 < M.vhi - M.vlo := sub_pos.mpr M.vlo_lt_vhi
        have hG0 : ∀ s, 0 ≤ Gbar M s := fun s => by unfold Gbar; exact le_min zero_le_one (le_max_left _ _)
        have hG1 : ∀ s, Gbar M s ≤ 1 := fun s => by unfold Gbar; exact min_le_left _ _
        have hGanti : ∀ s s', s ≤ s' → Gbar M s' ≤ Gbar M s := fun s s' h => by
          unfold Gbar
          exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right (by linarith) hden.le))
        have hGc : Continuous (Gbar M) := by
          unfold Gbar
          exact continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const _))
        have hsr_bound : ∀ α' v' D s I, 0 ≤ I → s ∈ Set.Icc 0 M.p →
            saleRevenue M α' D v' s I ≤ M.p * I := by
          intro α' v' D s I hI hs
          have h1 : ∀ K, s * min K I ≤ M.p * I := fun K =>
            le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.1)
              (mul_le_mul_of_nonneg_right hs.2 hI)
          unfold saleRevenue
          split_ifs
          · exact h1 _
          · exact h1 _
          · exact mul_le_mul_of_nonneg_right hs.2 hI
        have hbdd : ∀ α' v' D I, 0 ≤ I →
            BddAbove ((fun s => saleRevenue M α' D v' s I) '' Set.Icc 0 M.p) := by
          intro α' v' D I hI
          refine ⟨M.p * I, ?_⟩
          rintro y ⟨s, hs, rfl⟩
          exact hsr_bound α' v' D s I hI hs
        have hne : (Set.Icc 0 M.p).Nonempty := ⟨0, le_refl _, by linarith⟩
        have hopt_le : ∀ α' v' D I, 0 ≤ I → optSaleRevenue M α' D v' I ≤ M.p * I := by
          intro α' v' D I hI
          apply csSup_le (hne.image _)
          rintro y ⟨s, hs, rfl⟩
          exact hsr_bound α' v' D s I hI hs
        have hopt_nonneg : ∀ α' v' D I, M.vB < v' → 0 ≤ I → 0 ≤ optSaleRevenue M α' D v' I := by
          intro α' v' D I hv hI
          have h0 : saleRevenue M α' D v' 0 I = 0 := by
            unfold saleRevenue
            rw [if_neg (by linarith), if_neg (by linarith), zero_mul]
          rw [← h0]
          exact le_csSup (hbdd α' v' D I hI) ⟨0, ⟨le_refl _, by linarith⟩, rfl⟩
        have hinc : ∀ α' v' D I1 I2 δ, 0 ≤ I1 →
            (∀ s ∈ Set.Icc 0 M.p, saleRevenue M α' D v' s I2 ≤ saleRevenue M α' D v' s I1 + δ) →
            optSaleRevenue M α' D v' I2 ≤ optSaleRevenue M α' D v' I1 + δ := by
          intro α' v' D I1 I2 δ hI1 h
          apply csSup_le (hne.image _)
          rintro y ⟨s, hs, rfl⟩
          have := le_csSup (hbdd α' v' D I1 hI1) ⟨s, hs, rfl⟩
          have h2 := h s hs
          unfold optSaleRevenue
          simp only at this ⊢
          linarith
        have hR1 : ∀ α' v' D I1 I2, 0 ≤ I1 → I1 ≤ I2 →
            optSaleRevenue M α' D v' I2 ≤ optSaleRevenue M α' D v' I1 + M.p * (I2 - I1) := by
          intro α' v' D I1 I2 hI1 hI12
          apply hinc α' v' D I1 I2 _ hI1
          intro s hs
          have hm : ∀ K, min K I2 - min K I1 ≤ I2 - I1 := fun K => by
            rcases le_total K I1 with h | h
            · rw [min_eq_left h, min_eq_left (le_trans h hI12)]; linarith
            · rw [min_eq_right h]; have := min_le_right K I2; linarith
          have hk : ∀ K, s * min K I2 ≤ s * min K I1 + M.p * (I2 - I1) := fun K => by
            have := mul_le_mul_of_nonneg_left (hm K) hs.1
            have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hI12)
            nlinarith
          unfold saleRevenue
          split_ifs
          · exact hk _
          · exact hk _
          · have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hI12); nlinarith
        have hR2 : ∀ α' v' D I1 I2, 0 ≤ α' → 0 ≤ D → α' * Gbar M v' * D ≤ I1 → I1 ≤ I2 →
            optSaleRevenue M α' D v' I2 ≤ optSaleRevenue M α' D v' I1 + M.vB * (I2 - I1) := by
          intro α' v' D I1 I2 hα' hD hK hI12
          have hI1 : 0 ≤ I1 := le_trans (mul_nonneg (mul_nonneg hα' (hG0 _)) hD) hK
          apply hinc α' v' D I1 I2 _ hI1
          intro s hs
          have hvB' : 0 ≤ M.vB * (I2 - I1) := mul_nonneg hvB0.le (sub_nonneg.mpr hI12)
          unfold saleRevenue
          split_ifs with h1 h2
          · have : Gbar M s * α' * D ≤ I1 := by
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hGanti _ _ h1) hα') hD
              linarith
            rw [min_eq_left this, min_eq_left (le_trans this hI12)]; linarith
          · have : Gbar M v' * α' * D ≤ I1 := by linarith
            rw [min_eq_left this, min_eq_left (le_trans this hI12)]; linarith
          · have hs' : s ≤ M.vB := le_of_not_gt h2
            have := mul_le_mul_of_nonneg_right hs' (sub_nonneg.mpr hI12); nlinarith
        have hrep : ∀ α' v' D I, M.vB < v' → 0 ≤ I → optSaleRevenue M α' D v' I =
            max (M.vB * I) (sSup ((fun s => s * min (Gbar M (max s v') * α' * D) I) '' Set.Icc M.vB M.p)) := by
          intro α' v' D I hv hI
          have hcomp : IsCompact (Set.Icc M.vB M.p) := isCompact_Icc
          have hcont : ContinuousOn (fun s => s * min (Gbar M (max s v') * α' * D) I) (Set.Icc M.vB M.p) := by
            apply Continuous.continuousOn
            exact continuous_id.mul (((hGc.comp (continuous_id.max continuous_const)).mul
              continuous_const).mul continuous_const |>.min continuous_const)
          have hbddC := hcomp.bddAbove_image hcont
          have hneC : (Set.Icc M.vB M.p).Nonempty := ⟨M.vB, le_refl _, hvBp.le⟩
          have heq : ∀ s, M.vB < s → saleRevenue M α' D v' s I = s * min (Gbar M (max s v') * α' * D) I := by
            intro s hs
            unfold saleRevenue
            split_ifs with h1 h2
            · rw [max_eq_left h1]
            · rw [max_eq_right (le_of_not_ge h1)]
          have hupper : ∀ s ∈ Set.Icc 0 M.p, saleRevenue M α' D v' s I ≤
              max (M.vB * I) (sSup ((fun s => s * min (Gbar M (max s v') * α' * D) I) '' Set.Icc M.vB M.p)) := by
            intro s hs
            by_cases hsv : M.vB < s
            · rw [heq s hsv]
              exact le_max_of_le_right (le_csSup hbddC ⟨s, ⟨hsv.le, hs.2⟩, rfl⟩)
            · have hs' : s ≤ M.vB := le_of_not_gt hsv
              unfold saleRevenue
              rw [if_neg (by linarith), if_neg hsv]
              exact le_max_of_le_left (mul_le_mul_of_nonneg_right hs' hI)
          have hbdd' : BddAbove ((fun s => saleRevenue M α' D v' s I) '' Set.Icc 0 M.p) := by
            refine ⟨max (M.vB * I) (sSup ((fun s => s * min (Gbar M (max s v') * α' * D) I) '' Set.Icc M.vB M.p)), ?_⟩
            rintro y ⟨s, hs, rfl⟩
            exact hupper s hs
          apply le_antisymm
          · apply csSup_le (hne.image _)
            rintro y ⟨s, hs, rfl⟩
            exact hupper s hs
          · apply max_le
            · have h0 : saleRevenue M α' D v' M.vB I = M.vB * I := by
                unfold saleRevenue
                rw [if_neg (by linarith), if_neg (lt_irrefl _)]
              rw [← h0]
              exact le_csSup hbdd' ⟨M.vB, ⟨hvB0.le, hvBp.le⟩, rfl⟩
            · apply csSup_le (hneC.image _)
              rintro y ⟨s, hs, rfl⟩
              rcases eq_or_lt_of_le hs.1 with h | h
              · subst h
                have h0 : saleRevenue M α' D v' M.vB I = M.vB * I := by
                  unfold saleRevenue
                  rw [if_neg (by linarith), if_neg (lt_irrefl _)]
                calc M.vB * min (Gbar M (max M.vB v') * α' * D) I ≤ M.vB * I :=
                      mul_le_mul_of_nonneg_left (min_le_right _ _) hvB0.le
                  _ = _ := h0.symm
                  _ ≤ _ := le_csSup hbdd' ⟨M.vB, ⟨hvB0.le, hvBp.le⟩, rfl⟩
              · show s * min (Gbar M (max s v') * α' * D) I ≤ _
                rw [← heq s h]
                exact le_csSup hbdd' ⟨s, ⟨by linarith, hs.2⟩, rfl⟩
        have hmyo : ∀ D I, 0 ≤ I → optSaleRevenue M 0 D M.vhi I = M.vB * I := by
          intro D I hI
          have hv : M.vB < M.vhi := by have := M.vlo_lt_vhi; linarith
          apply le_antisymm
          · apply csSup_le (hne.image _)
            rintro y ⟨s, hs, rfl⟩
            show saleRevenue M 0 D M.vhi s I ≤ _
            unfold saleRevenue
            split_ifs with h1 h2
            · simp [min_eq_left hI]; positivity
            · simp [min_eq_left hI]; positivity
            · exact mul_le_mul_of_nonneg_right (le_of_not_gt h2) hI
          · have h0 : saleRevenue M 0 D M.vhi M.vB I = M.vB * I := by
              unfold saleRevenue
              rw [if_neg (by linarith), if_neg (lt_irrefl _)]
            rw [← h0]
            exact le_csSup (hbdd 0 M.vhi D I hI) ⟨M.vB, ⟨hvB0.le, hvBp.le⟩, rfl⟩
        have hgapA : ∀ t1 t2 : ℝ, 0 < t1 → t1 < t2 →
            ∫ x, (Set.Icc t1 t2).indicator M.f x = 0 → 0 < ∫ x, (Set.Iio t1).indicator M.f x →
            0 < ∫ x, (Set.Ioi t2).indicator M.f x → False := by
          have hdens := M.density
          have hmslr' := hmslr
          generalize M.f = f at hdens hmslr' ⊢
          intro t1 t2 ht1 ht12 hzero hlow hhigh
          have hnn := hdens.nonneg
          have hneg := hdens.eq_zero_of_neg
          have hint := hdens.integrable
          set g := hint.1.aemeasurable.mk f with hgdef
          have hg : Measurable g := hint.1.aemeasurable.measurable_mk
          have hfg : f =ᵐ[volume] g := hint.1.aemeasurable.ae_eq_mk
          set T := toMeasurable volume {x | f x ≠ g x} with hTdef
          have hT0 : volume T = 0 := by rw [hTdef, measure_toMeasurable]; exact hfg
          have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
          have hTsub : ∀ x, x ∉ T → f x = g x := fun x hx => by
            by_contra h; exact hx (subset_toMeasurable _ _ h)
          set A := ({x | 0 < g x} \ T) ∩ Set.Ioi 0 with hAdef
          have hAm : MeasurableSet A :=
            ((measurableSet_lt measurable_const hg).diff hTm).inter measurableSet_Ioi
          have hApos : ∀ x ∈ A, 0 < f x := fun x hx => by
            rw [hTsub x hx.1.2]; exact hx.1.1
          have hAx : ∀ x ∈ A, 0 < x := fun x hx => hx.2
          have hnull : ∀ U, volume (A ∩ U) = 0 → ∫ x, U.indicator f x = 0 := by
            intro U h0
            apply integral_eq_zero_of_ae
            have h3 : volume ((A ∩ U) ∪ T ∪ {0}) = 0 :=
              measure_union_null (measure_union_null h0 hT0) (measure_singleton 0)
            rw [Filter.EventuallyEq, ae_iff]
            apply measure_mono_null _ h3
            intro x hx
            simp only [Set.mem_setOf_eq, Pi.zero_apply] at hx
            by_contra hc
            have hxA : x ∉ A ∩ U := fun h => hc (Or.inl (Or.inl h))
            have hxT : x ∉ T := fun h => hc (Or.inl (Or.inr h))
            have hx0 : x ≠ 0 := fun h => hc (Or.inr h)
            apply hx
            by_cases hxU : x ∈ U
            · rw [Set.indicator_of_mem hxU]
              rcases lt_trichotomy x 0 with h|h|h
              · exact hneg x h
              · exact absurd h hx0
              · have := hTsub x hxT
                by_contra hfx
                have hgx : 0 < g x := by rw [← this]; exact lt_of_le_of_ne (hnn x) (Ne.symm hfx)
                exact hxA ⟨⟨⟨hgx, hxT⟩, h⟩, hxU⟩
            · rw [Set.indicator_of_notMem hxU]
          have hexp : ∀ B ⊆ A, MeasurableSet B → volume B ≠ 0 → 0 < volume (Real.exp ⁻¹' B) := by
            intro B hB hBm hpos
            rw [pos_iff_ne_zero]
            intro h0
            apply hpos
            have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
              (Real.differentiable_exp.differentiableOn) h0
            rw [Set.image_preimage_eq_inter_range, Real.range_exp] at this
            have hBeq : B ∩ Set.Ioi 0 = B := Set.inter_eq_left.mpr (fun x hx => hAx x (hB hx))
            rwa [hBeq] at this
          have hsteinhaus : ∀ B ⊆ A, MeasurableSet B → volume B ≠ 0 →
              ∃ ε > 0, ∀ d, |d| < ε → ∃ u w, Real.exp u ∈ B ∧ Real.exp w ∈ B ∧ u - w = d := by
            intro B hB hBm hpos
            have hE := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Real.exp ⁻¹' B)
              (hBm.preimage Real.measurable_exp) (hexp B hB hBm hpos)
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hE
            refine ⟨ε, hε, fun d hd => ?_⟩
            obtain ⟨u, hu, w, hw, huw⟩ := hball (show d ∈ Metric.ball (0:ℝ) ε by simpa [Metric.mem_ball] using hd)
            exact ⟨u, w, hu, hw, huw⟩
          -- b*
          have hhighA : volume (A ∩ Set.Ioi t2) ≠ 0 := fun h => by
            have := hnull _ h; linarith
          have hlowA : volume (A ∩ Set.Iio t1) ≠ 0 := fun h => by
            have := hnull _ h; linarith
          set Bs := {t : ℝ | volume (A ∩ Set.Ioo t2 t) = 0} with hBs
          have ht2B : t2 ∈ Bs := by simp [hBs]
          have hbdd : BddAbove Bs := by
            by_contra hnb
            rw [not_bddAbove_iff] at hnb
            apply hhighA
            have hsub : A ∩ Set.Ioi t2 ⊆ ⋃ n : ℕ, A ∩ Set.Ioo t2 n := by
              intro x hx
              obtain ⟨n, hn⟩ := exists_nat_gt x
              exact Set.mem_iUnion.mpr ⟨n, hx.1, hx.2, hn⟩
            apply measure_mono_null hsub
            apply measure_iUnion_null
            intro n
            obtain ⟨t, ht, hnt⟩ := hnb n
            exact measure_mono_null (Set.inter_subset_inter_right _ (Set.Ioo_subset_Ioo_right hnt.le)) ht
          set b := sSup Bs with hbdef
          have hb2 : t2 ≤ b := le_csSup hbdd ht2B
          have hbnull : volume (A ∩ Set.Ioo t2 b) = 0 := by
            have hsub : A ∩ Set.Ioo t2 b ⊆ ⋃ n : ℕ, A ∩ Set.Ioo t2 (b - 1 / ((n:ℝ) + 1)) := by
              intro x hx
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2.2)
              exact Set.mem_iUnion.mpr ⟨n, hx.1, hx.2.1, by linarith⟩
            apply measure_mono_null hsub
            apply measure_iUnion_null
            intro n
            have hlt : b - 1 / ((n:ℝ) + 1) < b := by
              have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
              linarith
            obtain ⟨t, ht, hnt⟩ := exists_lt_of_lt_csSup ⟨t2, ht2B⟩ hlt
            exact measure_mono_null (Set.inter_subset_inter_right _ (Set.Ioo_subset_Ioo_right hnt.le)) ht
          have hbpos : ∀ d > 0, volume (A ∩ Set.Ioo b (b + d)) ≠ 0 := by
            intro d hd h0
            have hmem : b + d ∈ Bs := by
              show volume (A ∩ Set.Ioo t2 (b + d)) = 0
              have hsub : A ∩ Set.Ioo t2 (b + d) ⊆ (A ∩ Set.Ioo t2 b) ∪ {b} ∪ (A ∩ Set.Ioo b (b + d)) := by
                intro x hx
                rcases lt_trichotomy x b with h|h|h
                · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, h⟩)
                · exact Or.inl (Or.inr h)
                · exact Or.inr ⟨hx.1, h, hx.2.2⟩
              exact measure_mono_null hsub
                (measure_union_null (measure_union_null hbnull (measure_singleton b)) h0)
            have := le_csSup hbdd hmem
            linarith
          -- gap null set
          have hIcc : (Set.Icc t1 t2).indicator f =ᵐ[volume] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun x => Set.indicator_nonneg (fun y _ => hnn y) x)
              (hint.indicator measurableSet_Icc)).mp hzero
          set N1 := {x | (Set.Icc t1 t2).indicator f x ≠ 0} with hN1
          have hN10 : volume N1 = 0 := by rw [hN1]; exact hIcc
          set N := N1 ∪ T ∪ (A ∩ Set.Ioo t2 b) with hN
          have hN0 : volume N = 0 := measure_union_null (measure_union_null hN10 hT0) hbnull
          have hNf : ∀ y, t1 ≤ y → y < b → y ∉ N → f y = 0 := by
            intro y hy1 hyb hyN
            have hyN1 : y ∉ N1 := fun h => hyN (Or.inl (Or.inl h))
            have hyT : y ∉ T := fun h => hyN (Or.inl (Or.inr h))
            have hyA : y ∉ A ∩ Set.Ioo t2 b := fun h => hyN (Or.inr h)
            by_cases hy2 : y ≤ t2
            · by_contra hfy
              apply hyN1
              show (Set.Icc t1 t2).indicator f y ≠ 0
              rw [Set.indicator_of_mem (show y ∈ Set.Icc t1 t2 from ⟨hy1, hy2⟩)]; exact hfy
            · have hy2' : t2 < y := lt_of_not_ge hy2
              by_contra hfy
              have hfy' : 0 < f y := lt_of_le_of_ne (hnn y) (Ne.symm hfy)
              have hgy : 0 < g y := by rw [← hTsub y hyT]; exact hfy'
              have hy0 : (0:ℝ) < y := by linarith
              exact hyA ⟨⟨⟨hgy, hyT⟩, hy0⟩, hy2', hyb⟩
          -- Steinhaus applications
          have hb0 : 0 < b := by linarith
          have hA1m : MeasurableSet (A ∩ Set.Iio t1) := hAm.inter measurableSet_Iio
          have hA3m : MeasurableSet (A ∩ Set.Ioi b) := hAm.inter measurableSet_Ioi
          have hA3 : volume (A ∩ Set.Ioi b) ≠ 0 := by
            intro h0
            apply hbpos 1 one_pos
            exact measure_mono_null (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioi_self) h0
          obtain ⟨ε1, hε1, h1⟩ := hsteinhaus _ Set.inter_subset_left hA1m hlowA
          obtain ⟨ε3, hε3, h3⟩ := hsteinhaus _ Set.inter_subset_left hA3m hA3
          have hlog : 0 < Real.log (t2 / t1) := Real.log_pos ((one_lt_div ht1).mpr ht12)
          set δ := min (min ε1 ε3) (Real.log (t2 / t1)) / 2 with hδ
          have hδ0 : 0 < δ := half_pos (lt_min (lt_min hε1 hε3) hlog)
          have hδ1 : δ < ε1 := by
            have := min_le_left (min ε1 ε3) (Real.log (t2 / t1)); have := min_le_left ε1 ε3; linarith
          have hδ3 : δ < ε3 := by
            have := min_le_left (min ε1 ε3) (Real.log (t2 / t1)); have := min_le_right ε1 ε3; linarith
          have hδl : δ < Real.log (t2 / t1) := by
            have := min_le_right (min ε1 ε3) (Real.log (t2 / t1)); linarith
          set l := Real.exp (-δ) with hl
          have hl0 : 0 < l := Real.exp_pos _
          have hl1 : l ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hle : l * Real.exp δ = 1 := by rw [hl, ← Real.exp_add]; simp
          have hlt2 : t1 < l * t2 := by
            have h1 : Real.exp δ < t2 / t1 := by
              calc Real.exp δ < Real.exp (Real.log (t2 / t1)) := Real.exp_lt_exp.mpr hδl
                _ = t2 / t1 := Real.exp_log (div_pos (by linarith) ht1)
            rw [lt_div_iff₀ ht1] at h1
            have : t1 = l * (Real.exp δ * t1) := by rw [← mul_assoc, hle, one_mul]
            rw [this]
            exact mul_lt_mul_of_pos_left (by linarith) hl0
          have hexpδ : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ0
          -- x2
          have hW : volume ((A ∩ Set.Ioo b (b * Real.exp δ)) \ ((fun x => l * x) ⁻¹' N)) ≠ 0 := by
            rw [measure_sdiff_null (by rw [Real.volume_preimage_mul_left hl0.ne', hN0, mul_zero])]
            have := hbpos (b * (Real.exp δ - 1)) (mul_pos hb0 (by linarith))
            rwa [show b + b * (Real.exp δ - 1) = b * Real.exp δ by ring] at this
          obtain ⟨x2, ⟨hx2A, hx2b, hx2b'⟩, hx2N⟩ := MeasureTheory.nonempty_of_measure_ne_zero hW
          have hfx2 : f (l * x2) = 0 := by
            apply hNf _ _ _ hx2N
            · have : l * t2 ≤ l * x2 := mul_le_mul_of_nonneg_left (by linarith) hl0.le
              linarith
            · calc l * x2 < l * (b * Real.exp δ) := mul_lt_mul_of_pos_left hx2b' hl0
                _ = b := by rw [mul_comm b, ← mul_assoc, hle, one_mul]
          obtain ⟨u1, w1, hu1, hw1, huw1⟩ := h1 δ (by rw [abs_of_pos hδ0]; exact hδ1)
          obtain ⟨u3, w3, hu3, hw3, huw3⟩ := h3 δ (by rw [abs_of_pos hδ0]; exact hδ3)
          have hl1' : l * Real.exp u1 = Real.exp w1 := by
            rw [hl, ← Real.exp_add]; congr 1; linarith
          have hl3' : l * Real.exp u3 = Real.exp w3 := by
            rw [hl, ← Real.exp_add]; congr 1; linarith
          have hx1x2 : Real.exp u1 ≤ x2 := by linarith [hu1.2.out, hb2]
          have hx2x3 : x2 ≤ Real.exp u3 := by
            have : Real.exp u3 = Real.exp w3 * Real.exp δ := by rw [← Real.exp_add]; congr 1; linarith
            rw [this]
            have := hw3.2.out
            nlinarith
          have hS1 : Real.exp u1 ∈ {x | 0 < f x} := hApos _ hu1.1
          have hS2 : x2 ∈ {x | 0 < f x} := hApos _ hx2A
          have hS3 : Real.exp u3 ∈ {x | 0 < f x} := hApos _ hu3.1
          have hr1 : 0 < f (l * Real.exp u1) / f (Real.exp u1) := by
            rw [hl1']; exact div_pos (hApos _ hw1.1) (hApos _ hu1.1)
          have hr3 : 0 < f (l * Real.exp u3) / f (Real.exp u3) := by
            rw [hl3']; exact div_pos (hApos _ hw3.1) (hApos _ hu3.1)
          have hr2 : f (l * x2) / f x2 = 0 := by rw [hfx2, zero_div]
          rcases hmslr' l hl0 hl1 with hm | hm
          · have := hm hS1 hS2 hx1x2
            simp only at this
            linarith
          · have := hm hS2 hS3 hx2x3
            simp only at this
            linarith
        have hnn := M.density.nonneg
        have hneg := M.density.eq_zero_of_neg
        have hfint := M.density.integrable
        have hf1 := M.density.integral_eq_one
        have hxf := M.density.integrable_mul_id
        have hp0 : 0 < M.p := by linarith
        have hv : v ∈ Set.Icc M.vlo M.vhi := heq.2.2.1
        have hvB : M.vB < v := by have := M.vlo_ge; have := M.p_lt_vM; linarith [hv.1]
        set ξ := xi M α v with hξ
        have hξ1 : 1 - ξ = α * Gbar M v := by rw [hξ]; unfold xi; ring
        have hξ0 : 0 ≤ ξ := by
          have := mul_le_mul hα1 (hG1 v) (hG0 v) zero_le_one; linarith
        have hξle : ξ ≤ 1 := by have := mul_nonneg hα0.le (hG0 v); linarith
        have hxi0 : xi M 0 M.vhi = 1 := by unfold xi; ring
        -- integrands
        have hprofM : ∀ t, profit M 0 c t M.vhi =
            ∫ x, (M.p * min t x - c * t + M.vB * max (t - x) 0) * M.f x := by
          intro t; unfold profit; congr 1; ext x
          rw [hxi0, one_mul, hmyo _ _ (le_max_right _ _)]
        have hprofS : ∀ t, profit M α c t v =
            ∫ x, (M.p * min t (ξ * x) - c * t + optSaleRevenue M α x v (max (t - ξ * x) 0)) * M.f x :=
          fun t => rfl
        -- generic integrability
        have hintgen : ∀ h : ℝ → ℝ, AEStronglyMeasurable h volume → ∀ K1 K2 : ℝ,
            (∀ x, |h x| ≤ K1 + K2 * |x|) → Integrable (fun x => h x * M.f x) := by
          intro h hm K1 K2 hb
          refine Integrable.mono' ((hfint.const_mul K1).add (hxf.abs.const_mul K2))
            (hm.mul hfint.1) (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn x)]
          show _ ≤ K1 * M.f x + K2 * |x * M.f x|
          rw [abs_mul x, abs_of_nonneg (hnn x)]
          have := mul_le_mul_of_nonneg_right (hb x) (hnn x)
          linarith
        have hminb : ∀ t y x : ℝ, |y| ≤ |x| → |min t y| ≤ |t| + |x| := by
          intro t y x hy
          rw [abs_le]
          constructor
          · have := neg_abs_le t; have := neg_abs_le y
            exact le_min (by linarith [abs_nonneg x]) (by linarith [abs_nonneg t])
          · have := min_le_left t y; have := le_abs_self t; linarith [abs_nonneg x]
        have hmaxb : ∀ t y x : ℝ, |y| ≤ |x| → |max (t - y) 0| ≤ |t| + |x| := by
          intro t y x hy
          rw [abs_of_nonneg (le_max_right _ _)]
          apply max_le _ (by positivity)
          have := le_abs_self t; have := neg_abs_le y; linarith
        have hMint : ∀ t, Integrable (fun x => (M.p * min t x - c * t + M.vB * max (t - x) 0) * M.f x) := by
          intro t
          apply hintgen _ (by fun_prop : Continuous fun x => M.p * min t x - c * t + M.vB * max (t - x) 0).aestronglyMeasurable
            ((M.p + |c| + M.vB) * |t|) (M.p + M.vB)
          intro x
          have h1 := hminb t x x le_rfl
          have h2 := hmaxb t x x le_rfl
          have h3 : |c * t| = |c| * |t| := abs_mul _ _
          calc |M.p * min t x - c * t + M.vB * max (t - x) 0|
              ≤ |M.p * min t x| + |c * t| + |M.vB * max (t - x) 0| := by
                have := abs_add_le (M.p * min t x - c * t) (M.vB * max (t - x) 0)
                have := abs_sub (M.p * min t x) (c * t)
                linarith
            _ = M.p * |min t x| + |c| * |t| + M.vB * |max (t - x) 0| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hvB0]
            _ ≤ M.p * (|t| + |x|) + |c| * |t| + M.vB * (|t| + |x|) := by
                gcongr
            _ = _ := by ring
        have hSint : ∀ t, Integrable (fun x =>
            (M.p * min t (ξ * x) - c * t + optSaleRevenue M α x v (max (t - ξ * x) 0)) * M.f x) := by
          intro t
          have hcont : Continuous (fun x => M.p * min t (ξ * x) - c * t + max (M.vB * max (t - ξ * x) 0)
              (sSup ((fun s => s * min (Gbar M (max s v) * α * x) (max (t - ξ * x) 0)) '' Set.Icc M.vB M.p))) := by
            have hs : Continuous (fun x => sSup ((fun s => s * min (Gbar M (max s v) * α * x)
                (max (t - ξ * x) 0)) '' Set.Icc M.vB M.p)) := by
              apply IsCompact.continuous_sSup (f := fun x s => s * min (Gbar M (max s v) * α * x)
                (max (t - ξ * x) 0)) isCompact_Icc
              show Continuous (fun z : ℝ × ℝ => z.2 * min (Gbar M (max z.2 v) * α * z.1) (max (t - ξ * z.1) 0))
              fun_prop
            fun_prop
          have hmeas : AEStronglyMeasurable (fun x => M.p * min t (ξ * x) - c * t +
              optSaleRevenue M α x v (max (t - ξ * x) 0)) volume := by
            refine hcont.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x => ?_)
            simp only
            rw [hrep α v x _ hvB (le_max_right _ _)]
          apply hintgen _ hmeas ((2 * M.p + |c|) * |t|) (2 * M.p)
          intro x
          have hy : |ξ * x| ≤ |x| := by
            rw [abs_mul, abs_of_nonneg hξ0]; exact mul_le_of_le_one_left (abs_nonneg _) hξle
          have h1 := hminb t _ x hy
          have h2 := hmaxb t _ x hy
          have h3 : |c * t| = |c| * |t| := abs_mul _ _
          have ho1 := hopt_le α v x (max (t - ξ * x) 0) (le_max_right _ _)
          have ho2 := hopt_nonneg α v x (max (t - ξ * x) 0) hvB (le_max_right _ _)
          have h4 : |optSaleRevenue M α x v (max (t - ξ * x) 0)| ≤ M.p * (|t| + |x|) := by
            rw [abs_of_nonneg ho2]
            have := le_abs_self (max (t - ξ * x) 0)
            have := mul_le_mul_of_nonneg_left (le_trans this h2) hp0.le
            linarith
          calc |M.p * min t (ξ * x) - c * t + optSaleRevenue M α x v (max (t - ξ * x) 0)|
              ≤ |M.p * min t (ξ * x)| + |c * t| + |optSaleRevenue M α x v (max (t - ξ * x) 0)| := by
                have := abs_add_le (M.p * min t (ξ * x) - c * t) (optSaleRevenue M α x v (max (t - ξ * x) 0))
                have := abs_sub (M.p * min t (ξ * x)) (c * t)
                linarith
            _ ≤ M.p * (|t| + |x|) + |c| * |t| + M.p * (|t| + |x|) := by
                rw [abs_mul, abs_of_pos hp0, h3]
                have := mul_le_mul_of_nonneg_left h1 hp0.le
                linarith
            _ = _ := by ring
        have hmin : ∀ t y : ℝ, min t y = t - max (t - y) 0 := by
          intro t y
          rcases le_total t y with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]; ring
        -- pointwise difference inequality
        have hpt : ∀ x : ℝ, 0 ≤ x → ∀ t1 t2 : ℝ, t1 ≤ t2 →
            (M.p * min t2 (ξ * x) + optSaleRevenue M α x v (max (t2 - ξ * x) 0)) -
              (M.p * min t1 (ξ * x) + optSaleRevenue M α x v (max (t1 - ξ * x) 0)) ≤
            (M.p * min t2 x + M.vB * max (t2 - x) 0) - (M.p * min t1 x + M.vB * max (t1 - x) 0) := by
          intro x hx
          set a := ξ * x with ha
          have ha0 : 0 ≤ a := mul_nonneg hξ0 hx
          have hax : a ≤ x := mul_le_of_le_one_left hx hξle
          have hK : α * Gbar M v * x = x - a := by rw [← hξ1, ha]; ring
          set R := fun I => optSaleRevenue M α x v I with hR
          set G := fun t => (M.p * min t x + M.vB * max (t - x) 0) -
            (M.p * min t a + R (max (t - a) 0)) with hG
          have key : ∀ t1 t2, t1 ≤ t2 → G t1 ≤ G t2 := by
            have c1 : ∀ t1 t2, t1 ≤ t2 → t2 ≤ x → G t1 ≤ G t2 := by
              intro t1 t2 h12 h2x
              simp only [hG, hR]
              rw [hmin t1 x, hmin t2 x, hmin t1 a, hmin t2 a, max_eq_right (by linarith : t1 - x ≤ 0),
                max_eq_right (by linarith : t2 - x ≤ 0)]
              have := hR1 α v x (max (t1 - a) 0) (max (t2 - a) 0) (le_max_right _ _)
                (max_le_max (by linarith) le_rfl)
              linarith
            have c2 : ∀ t1 t2, t1 ≤ t2 → x ≤ t1 → G t1 ≤ G t2 := by
              intro t1 t2 h12 hx1
              simp only [hG, hR]
              rw [hmin t1 x, hmin t2 x, hmin t1 a, hmin t2 a, max_eq_left (by linarith : 0 ≤ t1 - x),
                max_eq_left (by linarith : 0 ≤ t2 - x), max_eq_left (by linarith : 0 ≤ t1 - a),
                max_eq_left (by linarith : 0 ≤ t2 - a)]
              have := hR2 α v x (t1 - a) (t2 - a) hα0.le hx (by rw [hK]; linarith) (by linarith)
              linarith
            intro t1 t2 h12
            by_cases h2 : t2 ≤ x
            · exact c1 t1 t2 h12 h2
            by_cases h1 : x ≤ t1
            · exact c2 t1 t2 h12 h1
            push_neg at h1 h2
            exact le_trans (c1 t1 x h1.le le_rfl) (c2 x t2 h2.le le_rfl)
          intro t1 t2 h12
          have := key t1 t2 h12
          simp only [hG, hR] at this
          linarith
        have hD : ∀ t1 t2 : ℝ, t1 ≤ t2 → profit M α c t2 v - profit M α c t1 v ≤
            profit M 0 c t2 M.vhi - profit M 0 c t1 M.vhi := by
          intro t1 t2 h12
          rw [hprofS, hprofS, hprofM, hprofM, ← integral_sub (hSint t2) (hSint t1),
            ← integral_sub (hMint t2) (hMint t1)]
          apply integral_mono ((hSint t2).sub (hSint t1)) ((hMint t2).sub (hMint t1))
          intro x
          simp only [Pi.sub_apply]
          rcases lt_or_ge x 0 with hx | hx
          · rw [hneg x hx]; simp
          · rw [← sub_mul, ← sub_mul]
            apply mul_le_mul_of_nonneg_right _ (hnn x)
            have := hpt x hx t1 t2 h12
            linarith
        have hP := fun (U : Set ℝ) (hU : MeasurableSet U) => hfint.indicator hU
        have hM1 : ∀ t1 t2 : ℝ, t1 ≤ t2 → (t2 - t1) * ((M.p - c) - (M.p - M.vB) *
            ∫ x, (Set.Iio t2).indicator M.f x) ≤ profit M 0 c t2 M.vhi - profit M 0 c t1 M.vhi := by
          intro t1 t2 h12
          have heq1 : (t2 - t1) * ((M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iio t2).indicator M.f x) =
              ∫ x, ((t2 - t1) * (M.p - c) * M.f x - (t2 - t1) * (M.p - M.vB) * (Set.Iio t2).indicator M.f x) := by
            rw [integral_sub (hfint.const_mul _) ((hP _ measurableSet_Iio).const_mul _),
              integral_const_mul, integral_const_mul, hf1]; ring
          rw [heq1, hprofM, hprofM, ← integral_sub (hMint t2) (hMint t1)]
          apply integral_mono ((hfint.const_mul _).sub ((hP _ measurableSet_Iio).const_mul _))
            ((hMint t2).sub (hMint t1))
          intro x
          simp only [Pi.sub_apply]
          rw [hmin t1 x, hmin t2 x]
          by_cases hx : x < t2
          · rw [Set.indicator_of_mem (show x ∈ Set.Iio t2 from hx)]
            have hm : max (t2 - x) 0 - max (t1 - x) 0 ≤ t2 - t1 := by
              rcases le_total (t1 - x) 0 with h | h
              · rw [max_eq_right h]
                have := max_le (show t2 - x ≤ t2 - t1 by linarith) (show (0:ℝ) ≤ t2 - t1 by linarith)
                linarith
              · rw [max_eq_left h, max_eq_left (by linarith)]; linarith
            have := mul_le_mul_of_nonneg_right hm (hnn x)
            have h2 : 0 ≤ M.p - M.vB := by linarith
            nlinarith [mul_le_mul_of_nonneg_left this h2]
          · push_neg at hx
            rw [Set.indicator_of_notMem (show x ∉ Set.Iio t2 from fun h => absurd h (not_lt.mpr hx)),
              max_eq_right (by linarith : t2 - x ≤ 0), max_eq_right (by linarith : t1 - x ≤ 0)]
            ring_nf; rfl
        have hM2 : ∀ t1 t2 : ℝ, t1 ≤ t2 → profit M 0 c t2 M.vhi - profit M 0 c t1 M.vhi ≤
            (t2 - t1) * ((M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iic t1).indicator M.f x) := by
          intro t1 t2 h12
          have heq1 : (t2 - t1) * ((M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iic t1).indicator M.f x) =
              ∫ x, ((t2 - t1) * (M.p - c) * M.f x - (t2 - t1) * (M.p - M.vB) * (Set.Iic t1).indicator M.f x) := by
            rw [integral_sub (hfint.const_mul _) ((hP _ measurableSet_Iic).const_mul _),
              integral_const_mul, integral_const_mul, hf1]; ring
          rw [heq1, hprofM, hprofM, ← integral_sub (hMint t2) (hMint t1)]
          apply integral_mono ((hMint t2).sub (hMint t1))
            ((hfint.const_mul _).sub ((hP _ measurableSet_Iic).const_mul _))
          intro x
          simp only [Pi.sub_apply]
          rw [hmin t1 x, hmin t2 x]
          by_cases hx : x ≤ t1
          · rw [Set.indicator_of_mem (show x ∈ Set.Iic t1 from hx),
              max_eq_left (by linarith : 0 ≤ t2 - x), max_eq_left (by linarith : 0 ≤ t1 - x)]
            ring_nf; rfl
          · push_neg at hx
            rw [Set.indicator_of_notMem (show x ∉ Set.Iic t1 from fun h => absurd h (not_le.mpr hx)),
              max_eq_right (by linarith : t1 - x ≤ 0)]
            have hm : 0 ≤ max (t2 - x) 0 := le_max_right _ _
            have := mul_nonneg hm (hnn x)
            have h2 : 0 ≤ M.p - M.vB := by linarith
            nlinarith [mul_nonneg h2 this]
        -- part 2
        have hS0 : profit M α c 0 v ≤ 0 := by
          rw [hprofS]
          apply integral_nonpos
          intro x
          simp only [Pi.zero_apply]
          rcases lt_or_ge x 0 with hx | hx
          · rw [hneg x hx, mul_zero]
          · have h1 : 0 ≤ ξ * x := mul_nonneg hξ0 hx
            rw [min_eq_left h1, max_eq_right (by linarith)]
            have := hopt_le α v x 0 le_rfl
            rw [mul_zero] at this
            have := hnn x
            nlinarith
        have hM0 : 0 ≤ profit M 0 c 0 M.vhi := by
          rw [hprofM]
          apply integral_nonneg
          intro x
          simp only [Pi.zero_apply]
          rcases lt_or_ge x 0 with hx | hx
          · rw [hneg x hx, mul_zero]
          · rw [min_eq_left hx, max_eq_right (by linarith)]; simp
        have hq0 : 0 ≤ q := heq.1
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push_neg at hlt
          obtain ⟨t1, ht1⟩ : ∃ t : ℝ, t = qm + (q - qm) / 3 := ⟨_, rfl⟩
          obtain ⟨t2, ht2⟩ : ∃ t : ℝ, t = qm + 2 * (q - qm) / 3 := ⟨_, rfl⟩
          have hqm0 : (0:ℝ) ≤ qm := hqm
          have ht10 : 0 < t1 := by rw [ht1]; linarith
          have h12 : t1 < t2 := by rw [ht1, ht2]; linarith
          have hA1 := hmax (show t1 ∈ Set.Ici (0:ℝ) from ht10.le)
          simp only [Set.mem_setOf_eq] at hA1
          have hB1 := hM1 qm t1 (by linarith)
          have hX1 : (M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iio t1).indicator M.f x ≤ 0 := by
            by_contra hc'
            push_neg at hc'
            have : 0 < (t1 - qm) * ((M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iio t1).indicator M.f x) :=
              mul_pos (by linarith) hc'
            linarith
          have hA2 := heq.2.1 (show t2 ∈ Set.Ici (0:ℝ) from by simp only [Set.mem_Ici]; linarith)
          simp only [Set.mem_setOf_eq] at hA2
          have hB2 := hD t2 q (by linarith)
          have hC2 := hM2 t2 q (by linarith)
          have hX2 : 0 ≤ (M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iic t2).indicator M.f x := by
            by_contra hc'
            push_neg at hc'
            have : (q - t2) * ((M.p - c) - (M.p - M.vB) * ∫ x, (Set.Iic t2).indicator M.f x) < 0 :=
              mul_neg_of_pos_of_neg (by linarith) hc'
            linarith
          have hsplit1 : ∫ x, (Set.Iic t2).indicator M.f x =
              (∫ x, (Set.Iio t1).indicator M.f x) + ∫ x, (Set.Icc t1 t2).indicator M.f x := by
            rw [← integral_add (hP (Set.Iio t1) measurableSet_Iio) (hP (Set.Icc t1 t2) measurableSet_Icc)]
            apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            show (Set.Iic t2).indicator M.f x = (Set.Iio t1).indicator M.f x + (Set.Icc t1 t2).indicator M.f x
            by_cases hx1 : x < t1
            · rw [Set.indicator_of_mem (show x ∈ Set.Iic t2 from by simp only [Set.mem_Iic]; linarith),
                Set.indicator_of_mem (show x ∈ Set.Iio t1 from hx1),
                Set.indicator_of_notMem (show x ∉ Set.Icc t1 t2 from fun h => by linarith [h.1])]; ring
            · push_neg at hx1
              by_cases hx2 : x ≤ t2
              · rw [Set.indicator_of_mem (show x ∈ Set.Iic t2 from hx2),
                  Set.indicator_of_notMem (show x ∉ Set.Iio t1 from fun h => by simp only [Set.mem_Iio] at h; linarith),
                  Set.indicator_of_mem (show x ∈ Set.Icc t1 t2 from ⟨hx1, hx2⟩)]; ring
              · push_neg at hx2
                rw [Set.indicator_of_notMem (show x ∉ Set.Iic t2 from fun h => by simp only [Set.mem_Iic] at h; linarith),
                  Set.indicator_of_notMem (show x ∉ Set.Iio t1 from fun h => by simp only [Set.mem_Iio] at h; linarith),
                  Set.indicator_of_notMem (show x ∉ Set.Icc t1 t2 from fun h => by linarith [h.2])]; ring
          have hsplit2 : ∫ x, M.f x =
              (∫ x, (Set.Iic t2).indicator M.f x) + ∫ x, (Set.Ioi t2).indicator M.f x := by
            rw [← integral_add (hP (Set.Iic t2) measurableSet_Iic) (hP (Set.Ioi t2) measurableSet_Ioi)]
            apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            show M.f x = (Set.Iic t2).indicator M.f x + (Set.Ioi t2).indicator M.f x
            by_cases hx2 : x ≤ t2
            · rw [Set.indicator_of_mem (show x ∈ Set.Iic t2 from hx2),
                Set.indicator_of_notMem (show x ∉ Set.Ioi t2 from fun h => by simp only [Set.mem_Ioi] at h; linarith)]; ring
            · push_neg at hx2
              rw [Set.indicator_of_notMem (show x ∉ Set.Iic t2 from fun h => by simp only [Set.mem_Iic] at h; linarith),
                Set.indicator_of_mem (show x ∈ Set.Ioi t2 from hx2)]; ring
          have hIccnn : 0 ≤ ∫ x, (Set.Icc t1 t2).indicator M.f x :=
            integral_nonneg (fun x => Set.indicator_nonneg (fun y _ => hnn y) x)
          have hpvB : 0 < M.p - M.vB := by linarith
          have hzero : ∫ x, (Set.Icc t1 t2).indicator M.f x = 0 := by
            have : (M.p - M.vB) * ∫ x, (Set.Icc t1 t2).indicator M.f x ≤ 0 := by
              have := congrArg (fun y => (M.p - M.vB) * y) hsplit1
              simp only [mul_add] at this
              linarith
            have := nonpos_of_mul_nonpos_right this hpvB
            linarith
          have hlow : 0 < ∫ x, (Set.Iio t1).indicator M.f x := by
            by_contra hc'
            push_neg at hc'
            have := mul_nonpos_of_nonneg_of_nonpos hpvB.le hc' 
            linarith
          have hhigh : 0 < ∫ x, (Set.Ioi t2).indicator M.f x := by
            have hs2 : (∫ x, (Set.Iic t2).indicator M.f x) + ∫ x, (Set.Ioi t2).indicator M.f x = 1 :=
              hsplit2.symm.trans hf1
            by_contra hc'
            push_neg at hc'
            have h1' : 1 ≤ ∫ x, (Set.Iic t2).indicator M.f x := by linarith
            have := mul_le_mul_of_nonneg_left h1' hpvB.le
            linarith
          exact hgapA t1 t2 ht10 h12 hzero hlow hhigh
        · have h1 := hD 0 q hq0
          have h2 : profit M 0 c q M.vhi ≤ profit M 0 c qm M.vhi := hmax (show q ∈ Set.Ici (0:ℝ) from hq0)
          linarith
      )
