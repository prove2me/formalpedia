-- Prove2me | solution 2 for AnonPricingLarge.lower_bound_A1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:44.84371+00:00
-- url     : https://prove2.me/submissions/261865e0-4b94-4d03-8591-5388d86bb8ca

import Theorems.hex_17.hex_22.Thm_AnonPricingLarge_appendix_sequential_lower
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Theorems.hex_aa.hex_82.Thm_AnonPricingLarge_triangle_pay
import Theorems.hex_e1.hex_1a.Thm_AnonPricingLarge_sequential_feasible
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

private lemma resample {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1)
      ((F i : Measure ℝ).prod (profileLaw F)) (profileLaw F) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨hm,(Measure.pi_eq (fun S hS => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun j _ => hS j))]
  have he : (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) ⁻¹' pi univ S =
      (S i) ×ˢ (pi univ (Function.update S i univ)) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i,?_⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨ht,h⟩ j
      by_cases hj : j = i
      · subst j; simpa using ht
      · simpa [Function.update_of_ne hj] using h j
  rw [he,Measure.prod_prod,profileLaw,Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self,measure_univ,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma resample_integral {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg : Integrable g (profileLaw F)) :
    Integrable (fun t => ∫ v, g (Function.update v i t) ∂profileLaw F) (F i : Measure ℝ) ∧
    (∫ t, ∫ v, g (Function.update v i t) ∂profileLaw F ∂(F i : Measure ℝ)) =
      ∫ v, g v ∂profileLaw F := by
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm := resample F i
  have hi := hm.integrable_comp_of_integrable hg
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod _ hi).symm.trans ?_
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hg.aestronglyMeasurable)).symm

private lemma interim_triangle {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (M : Mechanism n)
    (hf : IsFeasibleBIC k F M) (i : Fin n) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (hq1 : q ≤ 1)
    (hF : (F i : Measure ℝ) = triLaw r q) :
    let x := fun t => ∫ v, M.alloc (Function.update v i t) i ∂profileLaw F
    (∫ v, M.pay v i ∂profileLaw F) ≤ r*x (r/q) ∧
    x (r/q) ≤ 1 ∧
    q*x (r/q) ≤ ∫ v, M.alloc v i ∂profileLaw F := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  obtain ⟨hmA,hmP,ha,hfeas,hip,hip',hic,hir⟩ := hf
  let X (t : ℝ) := ∫ v, M.alloc (Function.update v i t) i ∂profileLaw F
  let P (t : ℝ) := ∫ v, M.pay (Function.update v i t) i ∂profileLaw F
  have hMeas := (measurable_pi_apply i).comp hmA
  have hai : Integrable (fun v => M.alloc v i) (profileLaw F) := Integrable.of_bound hMeas.aestronglyMeasurable 1
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hxi (t : ℝ) : Integrable (fun v => M.alloc (Function.update v i t) i) (profileLaw F) :=
    Integrable.of_bound (hMeas.comp measurable_update_left).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hX (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (ha _ _).1),?_⟩
    simpa using integral_mono (hxi t) (integrable_const (μ:=profileLaw F) (1:ℝ)) (fun v => (ha _ _).2)
  have hu (t v : ℝ) : interimUtility F M i t v = t*X v - P v := by
    rw [interimUtility,integral_sub ((hxi v).const_mul _) (hip i v),integral_const_mul]
  have hIC (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) : t*X v-P v ≤ t*X t-P t := by
    simpa only [hu] using hic i t v ht hv
  have hIR : P 0 ≤ 0 := by simpa [hu] using hir i 0 le_rfl
  obtain ⟨hipr,heqr⟩ := resample_integral F i _ (hip' i)
  obtain ⟨hixa,heqa⟩ := resample_integral F i _ hai
  change Integrable P (F i : Measure ℝ) at hipr
  rw [hF] at hipr
  have hh := triangle_pay r q hr hq.le hq1 X P (fun t _ => hX t) hIC hIR hipr
  change _ ≤ r*X (r/q) ∧ X (r/q) ≤ 1 ∧ q*X (r/q) ≤ _
  rw [← heqr, ← heqa]
  change (∫ t, P t ∂(F i : Measure ℝ)) ≤ _ ∧ _ ∧ _ ≤ ∫ t, X t ∂(F i : Measure ℝ)
  rw [hF]
  refine ⟨by simpa [hq.ne'] using hh,(hX _).2,?_⟩
  have hle : ENNReal.ofReal q • Measure.dirac (r/q) ≤ triLaw r q := by
    rw [triLaw,if_neg hq.ne']
    intro s; rw [Measure.add_apply]; exact le_add_self
  change Integrable X (F i : Measure ℝ) at hixa
  rw [hF] at hixa
  have h := integral_mono_measure hle (.of_forall (fun t => (hX t).1)) hixa
  simpa [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hq.le,smul_eq_mul] using h

private lemma tri_upper {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (r q : Fin n → ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (hF : ∀ i, (F i : Measure ℝ) = triLaw (r i) (q i))
    (S : Finset (Fin n)) (b : ℝ) (hb : 0 ≤ b) (hc : ∀ i ∉ S, r i / q i ≤ b) :
    OPT k F ≤ ENNReal.ofReal ((∑ i ∈ S, r i) + b*k) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro M; apply iSup_le; intro hf
  apply ENNReal.ofReal_le_ofReal
  let A (i : Fin n) := ∫ v, M.alloc v i ∂profileLaw F
  let P (i : Fin n) := ∫ v, M.pay v i ∂profileLaw F
  have hint i : Integrable (fun v => M.alloc v i) (profileLaw F) :=
    Integrable.of_bound ((measurable_pi_apply i).comp hf.1).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hf.2.2.1 _ _).1]; exact (hf.2.2.1 _ _).2)
  have hpos i : 0 ≤ A i := integral_nonneg (fun v => (hf.2.2.1 _ _).1)
  have hcap : ∑ i, A i ≤ k := by
    dsimp [A]
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const (μ:=profileLaw F) (k:ℝ)) hf.2.2.2.1
  have hh i := interim_triangle k F M hf i (r i) (q i) (hr i) (hq i) (hq1 i) (hF i)
  have hlo (i : Fin n) (hi : i ∉ S) : P i ≤ b*A i := by
    obtain ⟨hp,hx,hqA⟩ := hh i
    have hbq := (div_le_iff₀ (hq i)).mp (hc i hi)
    let x := ∫ v, M.alloc (Function.update v i (r i/q i)) i ∂profileLaw F
    have hxpos : 0 ≤ x := integral_nonneg (fun v => (hf.2.2.1 _ _).1)
    exact hp.trans (calc
      r i*x ≤ (b*q i)*x := mul_le_mul_of_nonneg_right hbq hxpos
      _ = b*(q i*x) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hqA hb)
  rw [integral_finsetSum _ (fun i _ => hf.2.2.2.2.2.1 i)]
  change ∑ i, P i ≤ _
  rw [← S.sum_add_sum_compl P]
  apply add_le_add
  · apply Finset.sum_le_sum; intro i _
    exact (hh i).1.trans (by simpa using mul_le_mul_of_nonneg_left (hh i).2.1 (hr i).le)
  · apply (Finset.sum_le_sum (fun i (hi : i ∈ Sᶜ) => hlo i (Finset.mem_compl.mp hi))).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg hpos).trans hcap) hb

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
  · let S := Finset.univ.filter (fun i : Fin (m+m^10) => (i:ℕ) < m)
    have hs : S.card = m := by
      suffices (∑ i : Fin (m+m^10), if (i:ℕ) < m then 1 else 0 : ℕ) = m by simpa [S,Finset.sum_boole] using this
      rw [Fin.sum_univ_add]
      simp
    have hbound := tri_upper k F r q hr hq (fun i => (hq1 i).le) htri S (1/(k:ℝ)) (by positivity) (by
      intro i hi
      have hh : ¬ (i:ℕ) < m := by simpa [S] using hi
      simp [r,q,hh,ne_of_gt (show 0 < (m:ℝ) by linarith),div_eq_mul_inv])
    apply hbound.trans
    have hsum : (∑ i ∈ S, r i) = 1 := by
      calc
        _ = ∑ _i ∈ S, 1/(m:ℝ) := Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
        _ = 1 := by simp [hs,ne_of_gt (show 0 < (m:ℝ) by linarith)]
    rw [hsum]
    norm_num [ne_of_gt (show 0 < (k:ℝ) by linarith)]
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
    exact (appendix_sequential_lower k m hk hm _ (hF _ hm)).trans (sequential_feasible k _)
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
