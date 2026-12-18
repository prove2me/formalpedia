-- Prove2me | solution 1 for AnonPricingLarge.lower_bound_A1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:31.575779+00:00
-- url     : https://prove2.me/submissions/c3705106-671e-4051-bec9-d8ba390ad34a

import Theorems.hex_17.hex_22.Thm_AnonPricingLarge_appendix_sequential_lower
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Theorems.hex_28.hex_a2.Thm_AnonPricingLarge_lemma_1
import Theorems.hex_f0.hex_6d.Thm_AnonPricingLarge_triangular_positive_parameters
import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_36.hex_c9.Def_QuerySampleRev_rStar

open Topology Filter MeasureTheory Set AnonPricingLarge QuerySampleRev
open scoped ENNReal

private lemma cap_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (k : ℕ) (p : ℝ) :
    apRevenue k F p ≤ ENNReal.ofReal p * k := by
  unfold apRevenue
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫⁻ _ : Fin n → ℝ, (k : ℝ≥0∞) ∂profileLaw F := lintegral_mono (fun _ => Nat.cast_le.mpr (min_le_left _ _))
    _ = _ := by simp

private lemma sum_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (k : ℕ) (p : ℝ) :
    apRevenue k F p ≤ ∑ i, revenue (F i : Measure ℝ) p := by
  let B (i : Fin n) := (fun v : Fin n → ℝ => v i) ⁻¹' Ici p
  have hm (i) : MeasurableSet (B i) := measurableSet_Ici.preimage (measurable_pi_apply i)
  unfold apRevenue
  calc
    _ ≤ ENNReal.ofReal p * ∫⁻ v, ∑ i, (B i).indicator (fun _ => (1:ℝ≥0∞)) v ∂profileLaw F := by
      gcongr with v
      apply (Nat.cast_le.mpr (min_le_right _ _)).trans
      simp [B,Set.indicator, Finset.sum_boole]
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hm i)),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_indicator (hm i)]
      simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
      unfold revenue saleProb
      congr 1
      exact (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet

private lemma anonymous_bound (k h l : ℕ) (hk : 1 ≤ k) (F : Fin (h+l) → ProbabilityMeasure ℝ)
    (cap : ℝ) (hr : ENNReal.ofReal cap * k ≤ 1) (r : ℝ≥0∞) (hrev : h * r ≤ 1)
    (hhi : ∀ i : Fin (h+l), (i:ℕ) < h → rStar (F i : Measure ℝ) ≤ r)
    (hlo : ∀ i : Fin (h+l), h ≤ (i:ℕ) → ∀ p : ℝ, cap < p → (F i : Measure ℝ) (Ici p) = 0) :
    AP k F ≤ 1 := by
  apply iSup_le; intro p; apply iSup_le; intro hp
  by_cases hpc : p ≤ cap
  · exact (cap_bound F k p).trans ((by gcongr : ENNReal.ofReal p * k ≤ ENNReal.ofReal cap * k).trans hr)
  · apply (sum_bound F k p).trans
    rw [Fin.sum_univ_add]
    have hz (i : Fin l) : revenue (F (Fin.natAdd h i) : Measure ℝ) p = 0 := by
      simp [revenue, saleProb,hlo (Fin.natAdd h i) (show h ≤ h + (i:ℕ) by omega) p (lt_of_not_ge hpc)]
    simp only [hz,Finset.sum_const_zero,add_zero]
    apply le_trans _ hrev
    calc
      _ ≤ ∑ _ : Fin h, r := by
        apply Finset.sum_le_sum; intro i _
        apply le_trans _ (hhi (Fin.castAdd l i) i.isLt)
        exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
      _ = _ := by simp

private abbrev eligible {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) (i : Fin n) : Prop :=
  p i ≤ v i ∧ (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k

private lemma supply_cap {n : ℕ} (p v : Fin n → ℝ) (k : ℕ) :
    (Finset.univ.filter (fun i => p i ≤ v i ∧
    (Finset.univ.filter fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j).card < k)).card ≤ k := by
  classical
  let W := Finset.univ.filter (eligible p v k)
  suffices W.card ≤ k by convert! this using 5
  rcases W.eq_empty_or_nonempty with h | h
  · simp [h]
  let key (i : Fin n) := toLex (-p i,i)
  obtain ⟨i,hi,hmax⟩ := W.exists_max_image key h
  have hi' : eligible p v k i := (Finset.mem_filter.mp hi).2
  have hsub : W.erase i ⊆ Finset.univ.filter (fun j => (p i < p j ∨ p j = p i ∧ j < i) ∧ p j ≤ v j) := by
    intro j hj
    have hj' := Finset.mem_of_mem_erase hj
    have hj'' : eligible p v k j := (Finset.mem_filter.mp hj').2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, hj''.1⟩
    have hkey : key j < key i := lt_of_le_of_ne (hmax j hj') (fun he =>
      Finset.ne_of_mem_erase hj (congrArg (fun a => (ofLex a).2) he))
    simpa [key,Prod.Lex.toLex_lt_toLex] using hkey
  have hc := Finset.card_le_card hsub
  have hlt := hi'.2
  have hh := Finset.card_erase_add_one hi
  omega

private lemma sequential_bound {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (H : Finset (Fin n)) (cap : ℝ) (hcap : 0 ≤ cap)
    (hlo : ∀ i ∉ H, ∀ x : ℝ, cap < x → (F i : Measure ℝ) (Ici x) = 0) :
    SPP k F ≤ (∑ i ∈ H, rStar (F i : Measure ℝ)) + ENNReal.ofReal cap * k := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro p; apply iSup_le; intro hp
  let pay (i : Fin n) (v : Fin n → ℝ) : ℝ≥0∞ := if eligible p v k i then ENNReal.ofReal (p i) else 0
  let bid (i : Fin n) := (fun v : Fin n → ℝ => v i) ⁻¹' Ici (p i)
  have hm (i) : MeasurableSet (bid i) := measurableSet_Ici.preimage (measurable_pi_apply i)
  have hae : ∀ᵐ v ∂profileLaw F, ∀ i ∉ H, cap < p i → ¬ p i ≤ v i := by
    apply ae_all_iff.2; intro i
    by_cases hi : i ∈ H
    · simp [hi]
    by_cases hpc : cap < p i
    · simp only [hi,hpc,not_false_eq_true,forall_const]
      rw [ae_iff]; simp only [not_not]
      change (Measure.pi (fun i => (F i : Measure ℝ))) ((Function.eval i) ⁻¹' Ici (p i)) = 0
      rw [(measurePreserving_eval (fun i => (F i : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet]
      exact hlo i hi _ hpc
    · simp [hpc]
  let bnd (i : Fin n) := (bid i).indicator (fun _ => ENNReal.ofReal (p i))
  have hb i : Measurable (bnd i) := measurable_const.indicator (hm i)
  suffices (∫⁻ v, ∑ i, pay i v ∂profileLaw F) ≤ (∑ i ∈ H, rStar (F i : Measure ℝ)) + ENNReal.ofReal cap * k by
    convert! this using 6
  calc
    _ ≤ ∫⁻ v, (∑ i ∈ H, bnd i v) + ENNReal.ofReal cap * k ∂profileLaw F := by
      apply lintegral_mono_ae
      filter_upwards [hae] with v hv
      rw [← H.sum_add_sum_compl (fun i => pay i v)]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        by_cases hi : eligible p v k i
        · unfold pay bnd
          rw [if_pos hi,indicator_of_mem (show v ∈ bid i from hi.1)]
        · simp [pay,hi]
      · have hh (i : Fin n) (hi : i ∈ Hᶜ) : pay i v ≤ if eligible p v k i then ENNReal.ofReal cap else 0 := by
          by_cases he : eligible p v k i
          · unfold pay
            rw [if_pos he,if_pos he]
            exact ENNReal.ofReal_le_ofReal (le_of_not_gt (fun h => hv i (Finset.mem_compl.mp hi) h he.1))
          · simp [pay,he]
        apply (Finset.sum_le_sum hh).trans
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm (ENNReal.ofReal cap)]
        gcongr
        apply le_trans _ (supply_cap p v k)
        apply Finset.card_le_card
        exact Finset.filter_subset_filter _ (Finset.subset_univ _)
    _ = (∑ i ∈ H, revenue (F i : Measure ℝ) (p i)) + ENNReal.ofReal cap * k := by
      rw [lintegral_add_right _ measurable_const,lintegral_finsetSum _ (fun i _ => hb i)]
      simp only [lintegral_const,measure_univ,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold bnd
      rw [lintegral_indicator (hm i)]
      simp only [lintegral_const,Measure.restrict_apply_univ]
      congr 1
      exact (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet
    _ ≤ _ := by
      gcongr with i
      exact le_iSup_of_le (p i) (le_iSup_of_le (hp i) le_rfl)

private lemma individual_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    rStar (F i : Measure ℝ) ≤ AP k F := by
  apply iSup_le; intro p; apply iSup_le; intro hp
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : apRevenue k F p ≤ AP k F)
  unfold revenue saleProb apRevenue
  let B := (Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' Ici p
  have hm : MeasurableSet B := measurableSet_Ici.preimage (measurable_pi_apply i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (profileLaw F) B := (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet |>.symm
    _ = ∫⁻ v, B.indicator (fun _ => (1:ℝ≥0∞)) v ∂profileLaw F := by rw [lintegral_indicator hm]; simp
    _ ≤ _ := by
      apply lintegral_mono; intro v
      by_cases h : v ∈ B
      · rw [Set.indicator_of_mem h]
        change (1:ℝ≥0∞) ≤ ↑(min k (Finset.univ.filter (fun j => p ≤ v j)).card)
        exact_mod_cast (le_min hk (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
      · rw [Set.indicator_of_notMem h]; exact zero_le

private lemma appendix_upper (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (F : Fin (m + m^10) → ProbabilityMeasure ℝ)
    (hF : ∀ i, (F i : Measure ℝ) = if (i:ℕ) < m then triLaw (1/(m:ℝ)) (1/(m:ℝ)^2)
        else triLaw (1/((m:ℝ)*k)) (1/(m:ℝ))) :
    0 < AP k F ∧ AP k F ≤ 1 ∧ OPT k F ≤ 2 ∧
    (∀ i, IsValueLaw (F i : Measure ℝ) ∧ Supplement.IsQuasiRegular (F i : Measure ℝ) ∧
      rStar (F i : Measure ℝ) ≤ ENNReal.ofReal (1/(m:ℝ))) := by
  classical
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let r (i : Fin (m+m^10)) : ℝ := if (i:ℕ) < m then 1/m else 1/(m*k)
  let q (i : Fin (m+m^10)) : ℝ := if (i:ℕ) < m then 1/(m:ℝ)^2 else 1/m
  have hr i : 0 < r i := by dsimp [r]; split <;> positivity
  have hq i : 0 < q i := by dsimp [q]; split <;> positivity
  have hq1 i : q i < 1 := by
    dsimp [q]; split <;> apply (div_lt_one (by positivity)).2 <;> nlinarith [sq_nonneg ((m:ℝ)-1)]
  have htri i : (F i : Measure ℝ) = triLaw (r i) (q i) := by rw [hF]; dsimp [r,q]; split <;> rfl
  have hspec i := triangular_positive_parameters _ _ (hr i) (hq i) (hq1 i)
  have hmono i : rStar (F i : Measure ℝ) = ENNReal.ofReal (r i) := by rw [htri]; exact (hspec i).2.2.2.2
  have hhi (i : Fin (m+m^10)) (hi : (i:ℕ) < m) : rStar (F i : Measure ℝ) ≤ ENNReal.ofReal (1/(m:ℝ)) := by simp [hmono,r,hi]
  have hlo (i : Fin (m+m^10)) (hi : m ≤ (i:ℕ)) (p : ℝ) (hp : 1/(k:ℝ) < p) : (F i : Measure ℝ) (Ici p) = 0 := by
    rw [htri,(hspec i).2.2.1 _ (by linarith [show 0 < 1/(k:ℝ) by positivity])]
    have hc : r i / q i = 1/k := by simp [r,q,not_lt.mpr hi,ne_of_gt (show 0 < (m:ℝ) by linarith),div_eq_mul_inv]
    rw [hc,if_neg hp.not_ge]
  have hmr : (m:ℝ≥0∞) * ENNReal.ofReal (1/(m:ℝ)) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; simp [ne_of_gt (show 0 < (m:ℝ) by linarith)]
  have hkc : ENNReal.ofReal (1/(k:ℝ)) * k = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; simp [ne_of_gt (show 0 < (k:ℝ) by linarith)]
  let i₀ : Fin (m+m^10) := ⟨0,by omega⟩
  have hAPpos := (show 0 < rStar (F i₀ : Measure ℝ) by rw [hmono]; exact ENNReal.ofReal_pos.mpr (hr _)).trans_le (individual_bound F k hk i₀)
  refine ⟨hAPpos, anonymous_bound k m (m^10) hk F _ hkc.le _ hmr.le hhi hlo, ?_, ?_⟩
  · rw [lemma_1 k hk _ F r q hr (fun i => (hq i).le) (fun i => (hq1 i).le) htri]
    let S := Finset.univ.filter (fun i : Fin (m+m^10) => (i:ℕ) < m)
    have hs : S.card = m := by
      suffices (∑ i : Fin (m+m^10), if (i:ℕ) < m then 1 else 0 : ℕ) = m by simpa [S,Finset.sum_boole] using this
      rw [Fin.sum_univ_add]
      simp
    have hbound := sequential_bound k F S (1/(k:ℝ)) (by positivity) (fun i hi => hlo i (by simpa [S] using hi))
    apply hbound.trans
    rw [hkc]
    have hsum : (∑ i ∈ S, rStar (F i : Measure ℝ)) ≤ 1 := by
      apply le_trans (Finset.sum_le_sum (fun i (hi : i ∈ S) => hhi i (Finset.mem_filter.mp hi).2)) _
      simpa only [Finset.sum_const,nsmul_eq_mul,hs] using hmr.le
    calc
      _ ≤ 1+1 := add_le_add hsum (le_refl (1:ℝ≥0∞))
      _ = _ := by norm_num
  · intro i
    rw [htri]
    refine ⟨(hspec i).2.1,(hspec i).2.2.2.1,(hspec i).2.2.2.2.le.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    dsimp [r]; split <;> first | rfl | (apply one_div_le_one_div_of_le (by positivity); nlinarith [mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ (m:ℝ))])

private noncomputable def exampleFamily (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (i : Fin (m+m^10)) : ProbabilityMeasure ℝ :=
  if hm : 2 ≤ m then
    let r := if (i:ℕ) < m then 1/(m:ℝ) else 1/((m:ℝ)*k)
    let q := if (i:ℕ) < m then 1/(m:ℝ)^2 else 1/(m:ℝ)
    have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hr : 0 < r := by dsimp [r]; split <;> positivity
    have hq : 0 < q := by dsimp [q]; split <;> positivity
    have hq' : q < 1 := by dsimp [q]; split <;> apply (div_lt_one (by positivity)).2 <;> nlinarith [sq_nonneg ((m:ℝ)-1)]
    ⟨triLaw r q,(triangular_positive_parameters r q hr hq hq').1⟩
  else ⟨Measure.dirac 0,inferInstance⟩

private lemma example_data (k : ℕ) (hk : 1 ≤ k)
    (F : (m : ℕ) → Fin (m+m^10) → ProbabilityMeasure ℝ)
    (hF : ∀ m, 2 ≤ m → ∀ i, (F m i : Measure ℝ) = if (i:ℕ) < m then triLaw (1/(m:ℝ)) (1/(m:ℝ)^2)
        else triLaw (1/((m:ℝ)*k)) (1/(m:ℝ))) :
    (∀ m, 2 ≤ m → AP k (F m) ≤ 1) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, IsEpsLarge k ε (F m)) ∧
    Tendsto (fun m => OPT k (F m)) atTop (𝓝 2) := by
  have upper (m : ℕ) (hm : 2 ≤ m) := appendix_upper k m hk hm (F m) (hF _ hm)
  have lower (m : ℕ) (hm : 2 ≤ m) : ENNReal.ofReal (2-(2+2*(2:ℝ)^k)/m) ≤ OPT k (F m) := by
    let r (i : Fin (m+m^10)) : ℝ := if (i:ℕ) < m then 1/m else 1/(m*k)
    let q (i : Fin (m+m^10)) : ℝ := if (i:ℕ) < m then 1/(m:ℝ)^2 else 1/m
    have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hr i : 0 < r i := by dsimp [r]; split <;> positivity
    have hq i : 0 < q i := by dsimp [q]; split <;> positivity
    have hq1 i : q i ≤ 1 := by dsimp [q]; split <;> apply (div_le_one (by positivity)).2 <;> nlinarith [sq_nonneg ((m:ℝ)-1)]
    have htri i : (F m i : Measure ℝ) = triLaw (r i) (q i) := by rw [hF _ hm]; dsimp [r,q]; split <;> rfl
    rw [lemma_1 k hk _ (F m) r q hr (fun i => (hq i).le) hq1 htri]
    exact appendix_sequential_lower k m hk hm _ (hF _ hm)
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (2-(2+2*(2:ℝ)^k)/m)) atTop (𝓝 2) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=(2:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (2+2*(2:ℝ)^k)))
  have hopt : Tendsto (fun m => OPT k (F m)) atTop (𝓝 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
      ((eventually_ge_atTop 2).mono lower) ((eventually_ge_atTop 2).mono (fun m hm => (upper m hm).2.2.1))
  refine ⟨fun m hm => (upper _ hm).2.1, ?_, hopt⟩
  intro ε hε
  have hεm := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const hε
  have hb := hopt.eventually_const_lt (by norm_num : (1:ℝ≥0∞) < 2)
  filter_upwards [eventually_ge_atTop 2,hεm,hb] with m hm hsmall hrev
  intro i
  apply ((upper _ hm).2.2.2 i).2.2.trans
  calc
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hsmall.le
    _ = _ * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr

theorem solution :
    (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 2 ≤ worstRatio k ε) ∧
    (∀ k : ℕ, 1 ≤ k → 2 ≤ rho k) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ F : (m : ℕ) → Fin (m + m ^ 10) → ProbabilityMeasure ℝ,
      (∀ (m : ℕ) (i : Fin (m + m ^ 10)), (F m i : Measure ℝ) =
        if (i : ℕ) < m then triLaw (1 / (m : ℝ)) (1 / (m : ℝ) ^ 2)
        else triLaw (1 / ((m : ℝ) * k)) (1 / (m : ℝ))) →
      (∀ m : ℕ, 2 ≤ m → AP k (F m) ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, IsEpsLarge k ε (F m)) ∧
      Tendsto (fun m => OPT k (F m)) atTop (𝓝 2)) := by

  have hw (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) : 2 ≤ worstRatio k ε := by
    let F := exampleFamily k hk
    have hF (m : ℕ) (hm : 2 ≤ m) (i : Fin (m+m^10)) :
        (F m i : Measure ℝ) = if (i:ℕ) < m then triLaw (1/(m:ℝ)) (1/(m:ℝ)^2)
        else triLaw (1/((m:ℝ)*k)) (1/(m:ℝ)) := by
      by_cases hi : (i:ℕ) < m <;> simp [F,exampleFamily,hm,hi]
    obtain ⟨_,hlarge,hlim⟩ := example_data k hk F hF
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 2,hlarge ε hε] with m hm hlarge
    obtain ⟨hpos, hAP, hopt, hprops⟩ := appendix_upper k m hk hm (F m) (hF _ hm)
    calc
      OPT k (F m) = OPT k (F m) / 1 := (div_one _).symm
      _ ≤ OPT k (F m) / AP k (F m) := ENNReal.div_le_div_left hAP _
      _ ≤ worstRatio k ε := by
        unfold worstRatio
        apply le_iSup_of_le (m+m^10)
        apply le_iSup_of_le (F m)
        apply le_iSup_of_le ⟨fun i => (hprops i).1,fun i => (hprops i).2.1,hlarge,hpos,lt_of_le_of_lt hopt (by norm_num)⟩
        exact le_rfl
  exact ⟨fun k hk ε hε _ => hw k hk ε hε,
    fun k hk => le_iInf (fun ε => le_iInf (fun h => hw k hk ε h.1)),
    fun k hk F hF => example_data k hk F (fun m _ i => hF m i)⟩
