-- Prove2me | solution 1 for OODLearnable.finite_domain_positive_ood_risk_not_learnable
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:54:55.01105+00:00
-- url     : https://prove2.me/submissions/bc426dba-c319-4599-ae35-7b956f5e6132

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin dim))} {K : ℕ}
    (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (K + 1))) (hHmeas : ∀ h ∈ H, Measurable h) (hA1 : SeparateForOOD H)
    (D : Domain 𝒳 K) (hD : D ∈ (separateSpace : Set (Domain 𝒳 K))) (hfin : IsFiniteDiscrete D)
    (hout : 0 < ⨅ h ∈ H, riskOut ℓ D h) :
    ¬ IsLearnable ℓ (separateSpace : Set (Domain 𝒳 K)) H := by
  classical
  intro hL
  let 𝒟 : Set (Domain 𝒳 K) := separateSpace
  have h𝒟 : IsPriorUnknown 𝒟 := fun _ h _ => h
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
  obtain ⟨A,ε,hA,hm,ht,hs⟩ := (prior.2.1 h𝒟).mp hL
  obtain ⟨t,ht0⟩ := hfin.2
  let μ := (D.DO : Measure 𝒳)
  have res : μ.restrict (↑t : Set 𝒳) = μ := Measure.restrict_eq_self_of_ae_mem (by exact ht0)
  have expand (g) : riskOut ℓ D g = ∑ x ∈ t, (ℓ (g x) (Fin.last K) : ℝ≥0∞) * μ {x} := by
    have he := lintegral_finset (μ := μ) t (fun x => (ℓ (g x) (Fin.last K) : ℝ≥0∞))
    rw [res] at he
    exact he
  have weights : ∑ x ∈ t, μ {x} = 1 := by
    have he := lintegral_finset (μ := μ) t (fun _ => (1 : ℝ≥0∞))
    rw [res] at he
    simpa [μ] using he.symm
  have step (n) (hn : 1 ≤ n) : (⨅ g ∈ H, riskOut ℓ D g) ≤ ENNReal.ofReal (ε n) := by
    haveI : IsProbabilityMeasure (sampleMeasure D n) := by unfold sampleMeasure; infer_instance
    let F (x : 𝒳) (s : Fin n → 𝒳 × Fin K) : ℝ≥0∞ := ℓ (A n s x) (Fin.last K) * (μ {x})
    have atom (x) : AEMeasurable (F x) (sampleMeasure D n) ∧
        ∫⁻ s, F x s ∂sampleMeasure D n ≤ ENNReal.ofReal (ε n) * μ {x} := by
      by_cases hz : μ {x} = 0
      · simp [F,hz]
      have hx : x ∈ μ.support := (Measure.mem_support_iff_forall x).mpr fun U hU =>
        (pos_iff_ne_zero.mpr hz).trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
      let E : Domain 𝒳 K := {D with DO := ⟨Measure.dirac x,inferInstance⟩}
      have hE : E ∈ 𝒟 := by
        change Disjoint (marginalIn D).support (Measure.dirac x).support
        apply (show Disjoint (marginalIn D).support μ.support from hD).mono_right
        apply Set.Subset.trans (Measure.support_subset_of_isClosed (μ := Measure.dirac x) (t := ({x} : Set 𝒳)) isClosed_singleton (by simp))
        exact Set.singleton_subset_iff.mpr hx
      have hi := hs E hE 1 (by constructor <;> norm_num) n hn
      have ev (g) : riskOut ℓ E g = ℓ (g x) (Fin.last K) := by simp [E,riskOut]
      obtain ⟨g,hg,ex⟩ := hA1 x
      have iz : (⨅ g ∈ H, riskOut ℓ E g) = 0 := le_antisymm ((iInf₂_le g hg).trans (by simp [ev,ex,(hℓ _ _).2 rfl])) bot_le
      simp only [alphaRisk,sub_self, ENNReal.ofReal_zero,zero_mul,ENNReal.ofReal_one,one_mul,zero_add,iz] at hi
      simp only [ev] at hi
      have hm' : AEMeasurable (fun s => (ℓ (A n s x) (Fin.last K) : ℝ≥0∞)) (sampleMeasure D n) := hi.1
      refine ⟨hm'.mul_const _, ?_⟩
      simp only [F, mul_comm _ (μ {x}), lintegral_const_mul'' _ hm']
      exact mul_le_mul_right hi.2 _
    calc
      _ = ∫⁻ _, (⨅ g ∈ H, riskOut ℓ D g) ∂sampleMeasure D n := by simp
      _ ≤ ∫⁻ s, riskOut ℓ D (A n s) ∂sampleMeasure D n := lintegral_mono fun s => iInf₂_le _ (hA _ hn s)
      _ = ∫⁻ s, ∑ x ∈ t, F x s ∂sampleMeasure D n := lintegral_congr fun s => expand _
      _ = _ := lintegral_finsetSum' t (fun x _ => (atom x).1)
      _ ≤ ∑ x ∈ t, ENNReal.ofReal (ε n) * μ {x} := Finset.sum_le_sum fun x _ => (atom x).2
      _ = _ := by rw [← Finset.mul_sum,weights,mul_one]
  apply hout.not_ge
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (show Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht)
  exact (eventually_ge_atTop 1).mono step

end OODLearnable
