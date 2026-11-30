-- Prove2me | solution 1 for OODLearnable.overlap_breaks_linear_condition
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:55:31.903347+00:00
-- url     : https://prove2.me/submissions/d817fc54-c96d-4bd3-a595-63299fa552a5

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin dim))}
    {K : ℕ} (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (K + 1))) (hHmeas : ∀ h ∈ H, Measurable h)
    (𝒟 : Set (Domain 𝒳 K)) (h𝒟 : IsPriorUnknown 𝒟) (D : Domain 𝒳 K) (hD : D ∈ 𝒟)
    (hov : HasOverlap D) (hin : (⨅ h ∈ H, riskIn ℓ D h) = 0)
    (hout : (⨅ h ∈ H, riskOut ℓ D h) = 0) :
    ¬ LinearCondition ℓ 𝒟 H ∧ ¬ IsLearnable ℓ 𝒟 H := by
  classical
  obtain ⟨μ,hσ,hi,ho,hpos⟩ := hov
  letI := hσ
  haveI : IsFiniteMeasure (marginalIn D) := by unfold marginalIn; infer_instance
  let p := (marginalIn D).rnDeriv μ
  let q := (D.DO : Measure 𝒳).rnDeriv μ
  let ν := μ.withDensity (fun x => min (p x) (q x))
  have subI : ν ≤ marginalIn D := (withDensity_mono (μ := μ) (ae_of_all _ fun x => min_le_left (p x) (q x))).trans_eq (Measure.withDensity_rnDeriv_eq _ _ hi)
  have subO : ν ≤ (D.DO : Measure 𝒳) := (withDensity_mono (μ := μ) (ae_of_all _ fun x => min_le_right (p x) (q x))).trans_eq (Measure.withDensity_rnDeriv_eq _ _ ho)
  have pos : 0 < ν Set.univ := by
    rw [show ν Set.univ = ∫⁻ x, min (p x) (q x) ∂μ by simp [ν,withDensity_apply]]
    apply (lintegral_pos_iff_support ((Measure.measurable_rnDeriv _ _).min (Measure.measurable_rnDeriv _ _))).mpr
    convert hpos using 2
    ext x
    simp [Function.support,p,q,← pos_iff_ne_zero]
  let v (ij : Fin (K+1) × Fin (K+1)) : ℝ≥0 := if ij.1 = ij.2 then 1 else ℓ ij.1 ij.2
  obtain ⟨ij,-,hmin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let m : ℝ≥0∞ := v ij
  have hm : 0 < m := by
    change 0 < (↑(v ij) : ℝ≥0∞)
    rw [ENNReal.coe_pos]
    by_cases e : ij.1 = ij.2
    · simp [v,e]
    · simpa [v,e,pos_iff_ne_zero] using mt (hℓ _ _).mp e
  have lower {i j} (e : i ≠ j) : m ≤ ℓ i j := ENNReal.coe_le_coe.mpr (by simpa [v,e] using hmin (i,j) (Finset.mem_univ _))
  have bad : ¬ LinearCondition ℓ 𝒟 H := by
    intro lc
    let c := ENNReal.ofReal (1/2:ℝ)
    have hc : 0 < c := ENNReal.ofReal_pos.mpr (by norm_num)
    have eq := lc D hD (1/2) (by constructor <;> norm_num)
    simp only [hin,hout,mul_zero,add_zero] at eq
    have bd : c*(m*ν Set.univ) ≤ ⨅ h ∈ H, alphaRisk ℓ D (1/2) h := by
      refine le_iInf fun h => le_iInf fun hh => ?_
      let B := {x | h x = Fin.last K}
      have hB : MeasurableSet B := (hHmeas h hh) (measurableSet_singleton _)
      have idb : m * ν B ≤ riskIn ℓ D h := by
        apply (mul_le_mul_right (subI B) m).trans
        rw [marginalIn,Measure.map_apply measurable_fst hB, ← setLIntegral_const, ← lintegral_indicator (measurable_fst hB)]
        refine lintegral_mono fun z => ?_
        by_cases hz : z.1 ∈ B
        · simpa [Set.indicator_of_mem,Set.mem_preimage,hz] using lower (show h z.1 ≠ z.2.castSucc by rw [show h z.1 = Fin.last K from hz]; exact (Fin.castSucc_ne_last _).symm)
        · simp [Set.indicator,Set.mem_preimage,hz]
      have odb : m * ν Bᶜ ≤ riskOut ℓ D h := by
        apply (mul_le_mul_right (subO Bᶜ) m).trans
        rw [← setLIntegral_const, ← lintegral_indicator hB.compl]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ B
        · simp [hx]
        · simpa [hx] using lower (show h x ≠ Fin.last K from hx)
      rw [← measure_add_measure_compl hB,alphaRisk,show (1-(1/2:ℝ))=1/2 by norm_num]
      simpa only [mul_add,c] using mul_le_mul_right (add_le_add idb odb) c
    exact (pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' (mul_ne_zero hm.ne' pos.ne'))).not_ge (eq ▸ bd)
  refine ⟨bad, fun hL => bad (by
    classical
    have prior : (IsPriorUnknown (priorClosure 𝒟) ∧ 𝒟 ⊆ priorClosure 𝒟) ∧
      (IsPriorUnknown 𝒟 → (IsLearnable ℓ 𝒟 H ↔ IsStronglyLearnable ℓ 𝒟 H)) ∧
      (IsStronglyLearnable ℓ 𝒟 H ↔ IsLearnable ℓ (priorClosure 𝒟) H) := by
      classical
      have sub : 𝒟 ⊆ priorClosure 𝒟 := fun D hD => ⟨D, hD, D.piOut, rfl⟩
      have forward : IsStronglyLearnable ℓ 𝒟 H → IsLearnable ℓ (priorClosure 𝒟) H := by
        rintro ⟨A, ε, hA, hm, ht, h⟩
        refine ⟨A, ε, hA, hm, ht, ?_⟩
        rintro _ ⟨D,hD,a,rfl⟩ n hn
        exact h D hD a ⟨a.2.1,a.2.2.le⟩ n hn
      have back : IsLearnable ℓ (priorClosure 𝒟) H → IsStronglyLearnable ℓ 𝒟 H := by
        rintro ⟨A, ε, hA, hm, ht, h⟩
        refine ⟨A, ε, hA, hm, ht, ?_⟩
        intro D hD a ha n hn
        have interior (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1) :=
          h (withPrior D ⟨b,hb⟩) ⟨D,hD,⟨b,hb⟩,rfl⟩ n hn
        by_cases hlt : a < 1
        · exact interior a ⟨ha.1,hlt⟩
        have he : a = 1 := le_antisymm ha.2 (le_of_not_gt hlt)
        subst a
        obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
        let M : ℝ≥0 := ∑ i, ∑ j, ℓ i j
        have bound (i j) : ℓ i j ≤ M := by
          exact (Finset.single_le_sum (f := ℓ i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun k => ∑ l, ℓ k l) (fun _ _ => zero_le) (Finset.mem_univ i))
        have cont (g : 𝒳 → Fin (K+1)) : Continuous (fun t => alphaRisk ℓ D t g) := by
          have hi : riskIn ℓ D g ≤ M := by
            unfold riskIn
            exact (lintegral_mono (μ := (D.DI : Measure (𝒳 × Fin K))) (fun (p : 𝒳 × Fin K) => ENNReal.coe_le_coe.mpr (bound (g p.1) p.2.castSucc))).trans (by simp)
          have ho : riskOut ℓ D g ≤ M := by
            unfold riskOut
            exact (lintegral_mono (fun x => ENNReal.coe_le_coe.mpr (bound (g x) (Fin.last K)))).trans (by simp)
          exact ((ENNReal.continuous_mul_const (lt_of_le_of_lt hi ENNReal.coe_lt_top).ne).comp
            (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))).add
            ((ENNReal.continuous_mul_const (lt_of_le_of_lt ho ENNReal.coe_lt_top).ne).comp ENNReal.continuous_ofReal)
        let F := fun k (s : Fin n → 𝒳 × Fin K) => alphaRisk ℓ D (u k) (A n s)
        have meas (k) : AEMeasurable (F k) (sampleMeasure D n) := (interior _ ⟨(hu k).1.le,(hu k).2⟩).1
        have lim (s) : Tendsto (fun k => F k s) atTop (𝓝 (alphaRisk ℓ D 1 (A n s))) :=
          ((cont _).tendsto 1).comp hlim
        refine ⟨aemeasurable_of_tendsto_metrizable_ae' meas (ae_of_all _ lim), ?_⟩
        simp only [ENNReal.iInf_add]
        refine le_iInf fun g => le_iInf fun hg => ?_
        calc
          _ = ∫⁻ s, liminf (fun k => F k s) atTop ∂sampleMeasure D n := lintegral_congr fun s => (lim s).liminf_eq.symm
          _ ≤ _ := lintegral_liminf_le' meas
          _ ≤ liminf (fun k => alphaRisk ℓ D (u k) g + ENNReal.ofReal (ε n)) atTop := by
            refine liminf_le_liminf ?_
            exact Eventually.of_forall fun k => (interior _ ⟨(hu k).1.le,(hu k).2⟩).2.trans
              (add_le_add (iInf₂_le g hg) le_rfl)
          _ = _ := ((((cont g).tendsto 1).comp hlim).add tendsto_const_nhds).liminf_eq
      refine ⟨⟨?_, sub⟩, ?_, ⟨forward, back⟩⟩
      · rintro _ ⟨D,hD,a,rfl⟩ b
        exact ⟨D,hD,b,rfl⟩
      · intro h
        have eq : priorClosure 𝒟 = 𝒟 := Set.Subset.antisymm (by
          rintro _ ⟨D,hD,a,rfl⟩
          exact h D hD a) sub
        rw [eq] at forward back
        exact ⟨back,forward⟩
    obtain ⟨A, ε, hA, -, ht, hs⟩ := prior.2.1 h𝒟 |>.mp hL
    intro D hD a ha
    let b := ENNReal.ofReal (1-a)
    let c := ENNReal.ofReal a
    let I := ⨅ h ∈ H, riskIn ℓ D h
    let O := ⨅ h ∈ H, riskOut ℓ D h
    let V := ⨅ h ∈ H, alphaRisk ℓ D a h
    change V = b*I+c*O
    apply le_antisymm
    · have step (n : ℕ) (hn : 1 ≤ n) : V ≤ b*(I+ENNReal.ofReal (ε n))+c*(O+ENNReal.ofReal (ε n)) := by
        have hi := hs D hD 0 (by constructor <;> norm_num) n hn
        have ho := hs D hD 1 (by constructor <;> norm_num) n hn
        simp [alphaRisk] at hi ho
        haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
        calc
          V = ∫⁻ _, V ∂sampleMeasure D n := by simp
          _ ≤ ∫⁻ s, alphaRisk ℓ D a (A n s) ∂sampleMeasure D n := lintegral_mono fun s => iInf₂_le _ (hA _ hn s)
          _ = _ := by
            unfold alphaRisk
            rw [lintegral_add_left' (hi.1.const_mul _) _, lintegral_const_mul'' _ hi.1, lintegral_const_mul'' _ ho.1]
          _ ≤ _ := add_le_add (mul_le_mul_right hi.2 b) (mul_le_mul_right ho.2 c)
      have he : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
      have tI : Tendsto (fun n => I + ENNReal.ofReal (ε n)) atTop (𝓝 I) := by simpa using (tendsto_const_nhds (x := I)).add he
      have tO : Tendsto (fun n => O + ENNReal.ofReal (ε n)) atTop (𝓝 O) := by simpa using (tendsto_const_nhds (x := O)).add he
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (((ENNReal.continuous_const_mul (a := b) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp tI).add ((ENNReal.continuous_const_mul (a := c) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp tO))
      exact (eventually_ge_atTop 1).mono step
    · exact le_iInf fun g => le_iInf fun hg => add_le_add
        (mul_le_mul_right (iInf₂_le g hg) b) (mul_le_mul_right (iInf₂_le g hg) c))⟩

end OODLearnable
