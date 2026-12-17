-- Prove2me | solution 1 for PrivPrivSPA.average_phiWin
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:29:14.225702+00:00
-- url     : https://prove2.me/submissions/6a28e399-f220-44bc-a9dc-83c5ad21cfab

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma uniform_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (uniformIoo a b) := by
  constructor
  simp [uniformIoo,Real.volume_Ioo,ENNReal.inv_mul_cancel,ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)]
private lemma msbar (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma uniform_product (a b : ℝ) (hab : a < b) :
    Measure.pi (fun _ : Fin N => uniformIoo a b) =
      ((ENNReal.ofReal (b-a))⁻¹ ^ N) • (volume : Measure (Fin N → ℝ)).restrict
        (Set.univ.pi (fun _ => Set.Ioo a b)) := by
  let : IsProbabilityMeasure (uniformIoo a b) := uniform_prob hab
  rw [volume_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  simp [Measure.smul_apply,Measure.pi_pi,uniformIoo,Finset.prod_mul_distrib]
private lemma iid_distinct (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ s ∂Measure.pi (fun _ : Fin N => ν), Function.Injective s := by
  let μ := Measure.pi (fun _ : Fin N => ν)
  have hind := iIndepFun_pi (μ := fun _ : Fin N => ν) (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)
  have hpair (i j : Fin N) : ∀ᵐ s ∂μ, i ≠ j → s i ≠ s j := by
    by_cases hij : i = j
    · simp [hij]
    · have hp : ∀ᵐ x ∂ν.prod ν, x.1 ≠ x.2 := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
        filter_upwards with x
        filter_upwards [ν.ae_ne x] with y hy using Ne.symm hy
      have he := (hind.indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      change μ.map (fun s => (s i,s j)) = (μ.map (Function.eval i)).prod (μ.map (Function.eval j)) at he
      rw [(measurePreserving_eval _ i).map_eq,(measurePreserving_eval _ j).map_eq] at he
      rw [← he] at hp
      filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hp] with s hs using fun _ => hs
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i))] with s hs
  exact fun i j he => by_contra fun h => hs i j h he

theorem solution {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (hab : a < b) :
    (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, phiWin a b i = Measure.pi (fun _ : Fin N => uniformIoo a b) := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let ν := uniformIoo a b
  let : IsProbabilityMeasure ν := uniform_prob hab
  let : NullSingletonClass ν := ⟨fun x => by simp [ν,uniformIoo,Measure.smul_apply]⟩
  let μ := Measure.pi (fun _ : Fin N => ν)
  let A := @sbar N a b
  let box := Set.univ.pi (fun _ : Fin N => Set.Ioo a b)
  have hbox : ∀ᵐ s ∂μ, s ∈ box := by
    have ha : ∀ᵐ x ∂ν, x ∈ Set.Ioo a b := by
      apply ae_iff.mpr
      change (uniformIoo a b) (Set.Ioo a b)ᶜ = 0
      simp [uniformIoo]
    have H (i : Fin N) : ∀ᵐ s ∂μ, s i ∈ Set.Ioo a b := Measure.tendsto_eval_ae_ae ha
    filter_upwards [ae_all_iff.mpr H] with s hs using fun i _ => hs i
  have hpart : ∑ i, μ.restrict (A i) = μ := by
    ext t ht
    simp only [Measure.finsetSum_apply,Measure.restrict_apply ht]
    have H (i : Fin N) : μ (t ∩ A i) = ∫⁻ s in t, (A i).indicator (fun _ => (1:ℝ≥0∞)) s ∂μ := by
      rw [lintegral_indicator (msbar a b i),lintegral_const]
      simp [A,Measure.restrict_apply (msbar a b i),Set.inter_comm]
    simp_rw [H]
    rw [← lintegral_finsetSum _ fun i _ => measurable_const.indicator (msbar a b i)]
    calc
      _ = ∫⁻ _ in t, (1:ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hbox, ae_restrict_of_ae (iid_distinct (N := N) ν)] with s hs hinj
        obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := s)
        have hkA : s ∈ A k := ⟨fun j => hs j (Set.mem_univ _),hk⟩
        rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem hkA _
        · intro i _ hi
          exact Set.indicator_of_notMem (fun (h : s ∈ A i) => hi (hinj (h.2.trans hk.symm))) _
        · simp
      _ = _ := by simp
  have he (i j : Fin N) : μ (A i) = μ (A j) := by
    let e := Equiv.swap i j
    let T := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) e
    have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin N => ℝ) (fun _ => ν) e
    rw [← hmp.measure_preimage (s := A i) (msbar a b i).nullMeasurableSet]
    congr 1
    ext s
    have H (k : Fin N) : T s k = s (e.symm k) := by
      simpa [T] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) e s (e.symm k)
    change (∀ k, T s k ∈ Set.Ioo a b) ∧ T s i = maxv (T s) ↔ _
    have hM : maxv (T s) = maxv s := by simpa only [maxv,H] using (e.symm.iSup_comp (g := s))
    simp only [H,hM,e,Equiv.symm_swap,Equiv.swap_apply_left]
    change ((∀ k, s (Equiv.swap i j k) ∈ Set.Ioo a b) ∧ _) ↔ (∀ k, s k ∈ Set.Ioo a b) ∧ _
    refine and_congr_left fun _ => ?_
    constructor
    · intro h k
      simpa using h ((Equiv.swap i j) k)
    · intro h k
      exact h _
  have hm (i : Fin N) : μ (A i) = (N : ℝ≥0∞)⁻¹ := by
    have h := congrArg (fun θ : Measure (Fin N → ℝ) => θ Set.univ) hpart
    simp only [Measure.finsetSum_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      he _ i,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,measure_univ] at h
    have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    calc
      _ = (N : ℝ≥0∞)⁻¹ * (N * μ (A i)) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hn (by simp),one_mul]
      _ = _ := by rw [h,mul_one]
  let c : ℝ≥0∞ := (ENNReal.ofReal (b-a))⁻¹ ^ N
  have hc : c ≠ 0 := by simp [c]
  have hct : c ≠ ∞ := ENNReal.pow_ne_top (by simp [ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)])
  have hμ : μ = c • volume.restrict box := uniform_product a b hab
  have HA (i) : A i ⊆ box := fun s hs j _ => hs.1 j
  have HH (i) : (N:ℝ≥0∞)⁻¹ • phiWin a b i = μ.restrict (A i) := by
    have hvol : μ (A i) = c * volume (A i) := by
      rw [hμ,Measure.smul_apply,Measure.restrict_apply (msbar a b i),Set.inter_eq_left.mpr (HA i)]
      rfl
    have hnon : volume (A i) ≠ 0 := by
      intro h
      have H := hm i
      rw [hvol,h,mul_zero] at H
      exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)) H.symm
    have hfin : volume (A i) ≠ ∞ := by
      intro h
      have H := measure_ne_top μ (A i)
      rw [hvol,h,ENNReal.mul_top hc] at H
      exact H rfl
    rw [← hm i,hvol,phiWin,smul_smul,hμ,Measure.restrict_smul,Measure.restrict_restrict (msbar a b i),
      Set.inter_eq_left.mpr (HA i)]
    change (c * volume (A i) * (volume (A i))⁻¹) • _ = _
    rw [mul_assoc,ENNReal.mul_inv_cancel hnon hfin,mul_one]
  rw [Finset.smul_sum]
  simpa only [HH] using hpart
