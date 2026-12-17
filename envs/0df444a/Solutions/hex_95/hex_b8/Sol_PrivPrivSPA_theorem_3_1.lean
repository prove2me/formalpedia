-- Prove2me | solution 1 for PrivPrivSPA.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:43:20.243487+00:00
-- url     : https://prove2.me/submissions/816cd679-00ae-4db7-a357-75606ae58851

import Theorems.hex_aa.hex_15.Thm_PrivPrivSPA_uniform_ac_winner_signal
import Theorems.hex_b3.hex_f7.Thm_PrivPrivSPA_lemma_3_6
import Theorems.hex_3b.hex_43.Thm_PrivPrivSPA_lemma_3_3
import Theorems.hex_e1.hex_84.Thm_PrivPrivSPA_surplus_add_revenue
import Theorems.hex_e9.hex_15.Thm_PrivPrivSPA_local_winner_kernels
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma weight_meas (i : Fin N) : Measurable (tieWeight i) := by
  classical
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have he (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) hm
  have hc : Measurable (fun v : Fin N → ℝ => (numMax v : ℝ≥0∞)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (he j) measurable_const measurable_const
  exact hc.inv.ite (he i) measurable_const

private lemma tie_ae (P : SymPrior N) (i : Fin N) :
    ∀ᵐ v ∂tieWeightedLaw P i, v i = maxv v ∧ v ∈ P.pmf.support := by
  classical
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (weight_meas i)).mpr
  have h : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  filter_upwards [h] with v hv hn
  exact ⟨by by_contra h; simp [tieWeight,h] at hn,hv⟩

private lemma sbar_meas (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma phi_prob {a b : ℝ} (hab : a < b) (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := by
  let : Nonempty (Fin N) := ⟨i⟩
  let t := (a+b)/2
  let B (j : Fin N) := if j = i then Set.Ioo t b else Set.Ioo a t
  have hpos : 0 < volume (Set.univ.pi B) := by
    rw [volume_pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply ne_of_gt
    dsimp only [B]
    split <;> rw [Real.volume_Ioo,ENNReal.ofReal_pos] <;> dsimp [t] <;> linarith
  have hsub : Set.univ.pi B ⊆ sbar a b i := by
    intro s hs
    have hi : s i ∈ Set.Ioo t b := by simpa [B] using hs i (Set.mem_univ _)
    have hj (j) (h : j ≠ i) : s j ∈ Set.Ioo a t := by simpa [B,h] using hs j (Set.mem_univ _)
    refine ⟨fun j => ?_, le_antisymm (le_ciSup (Finite.bddAbove_range s) i) (ciSup_le fun j => ?_)⟩
    · by_cases h : j = i
      · subst j; exact ⟨lt_trans (by dsimp [t]; linarith) hi.1,hi.2⟩
      · exact ⟨(hj j h).1,(hj j h).2.trans (hi.1.trans hi.2)⟩
    · by_cases h : j = i
      · simp [h]
      · exact ((hj j h).2.trans hi.1).le
  have hfin : volume (sbar a b i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := volume (Set.univ.pi (fun _ : Fin N => Set.Ioo a b))) _ (measure_mono (fun s (h : s ∈ sbar a b i) j _ => h.1 j))
    simp [Real.volume_Ioo,volume_pi_pi]
  constructor
  simp [phiWin,Measure.smul_apply,ENNReal.inv_mul_cancel (hpos.trans_le (measure_mono hsub)).ne' hfin]


private lemma local_joint (P : SymPrior N) {a b : ℝ} (hab : a < b) (i : Fin N)
    (K : Kernel (Fin N → ℝ) (Fin N → ℝ)) [IsMarkovKernel K]
    (hμ : K ∘ₘ phiWin a b i = tieWeightedLaw P i)
    (he : ∀ s, tieWeightedLaw P i ≪ K s ∧ K s ≪ tieWeightedLaw P i)
    (hm : ∀ᵐ s ∂phiWin a b i, interim K s i = secmax s) :
    ∃ (ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) (_ : IsProbabilityMeasure ρ),
      ρ = ((phiWin a b i) ⊗ₘ K).map Prod.swap ∧
      ρ (winSet i ×ˢ sbar a b i)ᶜ = 0 ∧ ρ.map Prod.fst = tieWeightedLaw P i ∧
      ρ.map Prod.snd = phiWin a b i ∧
      (∀ᵐ s ∂phiWin a b i, interim (postOf ρ) s i = secmax s) ∧
      (∀ᵐ s ∂phiWin a b i, s ∈ shat a b i →
        ∀ j, WDAt (postOf ρ s) s j ∧ NRWAt (postOf ρ s) s j) := by
  let ν := phiWin a b i
  let : IsProbabilityMeasure ν := phi_prob hab i
  let ρ := (ν ⊗ₘ K).map Prod.swap
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  refine ⟨ρ,this,rfl,?_,?_,?_,?_,?_⟩
  · have h1 : ∀ᵐ s ∂ν, s ∈ sbar a b i := Measure.ae_smul_measure (ae_restrict_mem (sbar_meas _ _ _)) _
    have h2 : ∀ s, ∀ᵐ v ∂K s, v ∈ winSet i := fun s => Measure.AbsolutelyContinuous.ae_le (he s).2 ((tie_ae P i).mono fun v hv => hv.1)
    have hms : MeasurableSet (winSet i) := measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j)
    have hmss := hms.prod (sbar_meas a b i)
    apply ae_iff.mp
    apply (ae_map_iff measurable_swap.aemeasurable hmss).mpr
    apply (Measure.ae_compProd_iff (measurable_swap hmss)).mpr
    filter_upwards [h1] with s hs
    filter_upwards [h2 s] with v hv using ⟨hv,hs⟩
  · rw [show ρ.map Prod.fst = (ν ⊗ₘ K).snd from Measure.fst_map_swap,Measure.snd_compProd]
    exact hμ
  · exact Measure.snd_map_swap.trans (Measure.fst_compProd ν K)
  all_goals
    have hpost : postOf ρ =ᵐ[ν] K := by
      unfold postOf
      have hs : ρ.map Prod.swap = ν ⊗ₘ K := by
        simp [ρ,Measure.map_map measurable_swap measurable_swap,Function.comp_def]
      simp only [hs]
      exact condKernel_compProd _ _
  · filter_upwards [hpost,hm] with s hs h
    simpa only [interim,hs] using h
  · filter_upwards [hpost,hm] with s hs h
    rw [hs]
    intro htop j
    have heq (hj : s j = maxv s) : j = i := by
      by_contra hn
      exact (htop.2 j hn).not_ge (hj.ge.trans' (le_ciSup (Finite.bddAbove_range s) i))
    constructor
    · intro hj
      have hj' := heq hj
      subst j
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [Measure.AbsolutelyContinuous.ae_le (he s).2 (tie_ae P i)] with v hv using not_lt.mpr hv.1.ge
    · intro hj
      exact heq hj ▸ h

private lemma own_zero_joint (P : SymPrior N) (I : RealInfo P) (i : Fin N) (b : ℝ) :
    ∀ᵐ p ∂I.π, I.ownPosterior i (p.2 i) (Set.Ici b) = 0 → p.1 i < b := by
  let f (p : (Fin N → ℝ) × (Fin N → ℝ)) := (p.2 i,p.1 i)
  have hf : Measurable f := ((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
  let μ := I.π.map f
  let κ := I.ownPosterior i
  have : IsMarkovKernel κ := by dsimp [κ,InfoStructure.ownPosterior]; infer_instance
  have hκ : Measurable (fun t => κ t (Set.Ici b)) := Kernel.measurable_coe _ measurableSet_Ici
  have hm : MeasurableSet {p : ℝ × ℝ | κ p.1 (Set.Ici b) = 0 → p.2 < b} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurableSet_eq_fun (hκ.comp measurable_fst) measurable_const).compl.union
      (measurableSet_lt measurable_snd measurable_const))
  have H : ∀ᵐ p ∂μ, κ p.1 (Set.Ici b) = 0 → p.2 < b := by
    have he : μ.fst ⊗ₘ κ = μ := Measure.disintegrate μ μ.condKernel
    rw [← he]
    apply (Measure.ae_compProd_iff hm).mpr
    filter_upwards with t
    by_cases h : κ t (Set.Ici b) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx using fun _ => lt_of_not_ge hx
    · filter_upwards with x using fun hz => (h hz).elim
  exact ae_of_ae_map hf.aemeasurable H

private lemma bid_restricted_of_local (P : SymPrior N) (I : RealInfo P) (i : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ P.vbar) (hmarg : I.sigMarg i = uniformIoo a b)
    (K : Kernel (Fin N → ℝ) (Fin N → ℝ)) [IsMarkovKernel K]
    (hdom : ((phiWin a b i ⊗ₘ K).map Prod.swap) ≪ I.π)
    (htail : ∀ s, K s {v | b ≤ v i} ≠ 0) :
    I.BidRestricted i (truthful N P.vbar i) := by
  let ν := phiWin a b i
  let : IsProbabilityMeasure ν := phi_prob hab i
  let A := {t | I.ownPosterior i t (Set.Ici b) = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Ici) measurable_const
  have hgood := Measure.AbsolutelyContinuous.ae_le hdom (own_zero_joint P I i b)
  have H : ∀ᵐ sv ∂ν ⊗ₘ K, sv.1 i ∈ A → sv.2 i < b := ae_of_ae_map measurable_swap.aemeasurable hgood
  have hm : MeasurableSet {sv : (Fin N → ℝ) × (Fin N → ℝ) | sv.1 i ∈ A → sv.2 i < b} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurable_fst ((measurable_pi_apply (X := fun _ : Fin N => ℝ) i) hA)).compl.union
      (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const))
  have haen : ∀ᵐ s ∂ν, s i ∉ A := by
    filter_upwards [(Measure.ae_compProd_iff hm).mp H] with s hs
    intro h
    apply htail s
    exact measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun v hv => not_le.mpr (hv h))
  have Hm : ∀ᵐ t ∂ν.map (Function.eval i), t ∉ A :=
    (ae_map_iff (measurable_pi_apply i).aemeasurable hA.compl).mpr haen
  have hT := Measure.AbsolutelyContinuous.ae_le (uniform_ac_winner_signal a b hab i) Hm
  unfold InfoStructure.BidRestricted
  rw [hmarg]
  have hbounds : ∀ᵐ t ∂uniformIoo a b, t ∈ Set.Ioo a b :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  filter_upwards [hT,hbounds] with t ht htb
  have hpos : I.ownPosterior i t (Set.Ici t) ≠ 0 := fun hz => ht (measure_mono_null (Set.Ici_subset_Ici.mpr htb.2.le) hz)
  simp [truthful,Kernel.deterministic_apply,Measure.dirac_apply,min_eq_left (htb.2.le.trans hb),
    max_eq_right (ha.trans htb.1.le),hpos]

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
      I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.IsEfficient σ ∧ I.revenue σ = P.welMax := by
  classical
  obtain ⟨a,b,ha,hab,hb,H⟩ := local_winner_kernels hN P hP
  choose tail K hK hμ he hm using H
  choose ρ hp hρ hsupp hfst hsnd hmean hcell using fun i => local_joint P hab i (K i) (hμ i) (he i) (hm i)
  obtain ⟨I,hπ,hPP,hmarg,hcell',_⟩ := lemma_3_6 hN P a b ha hab hb ρ hsupp hfst hsnd hmean
  have hbds (i : Fin N) : ∀ᵐ t ∂I.sigMarg i, t ∈ Set.Ioo a b := by
    rw [hmarg]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  have hbox : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Ioo a b := by
    apply ae_all_iff.mpr
    intro i
    have hj : I.sigLaw.map (Function.eval i) = I.sigMarg i := by
      rw [InfoStructure.sigLaw,Measure.map_map (measurable_pi_apply i) measurable_snd]; rfl
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hj ▸ hbds i)
  have hatom (i : Fin N) : NullSingletonClass (I.sigMarg i) := by
    rw [hmarg]
    exact ⟨fun t => by simp [uniformIoo,Measure.smul_apply]⟩
  have hbox' (i : Fin N) : ∀ᵐ t ∂I.sigMarg i, t ∈ Set.Icc 0 P.vbar :=
    (hbds i).mono fun _ h => ⟨ha.trans h.1.le,h.2.le.trans hb⟩
  have hh := lemma_3_3 hN P I hPP hatom hbox'
    (by filter_upwards [hcell',hbox] with s hs hb i hi using (hs i ⟨hb,hi⟩ i).1)
    (by filter_upwards [hcell',hbox] with s hs hb i hi using (hs i ⟨hb,hi⟩ i).2)
  have adm (i : Fin N) : I.BidRestricted i (truthful N P.vbar i) := by
    apply bid_restricted_of_local P I i ha hab hb (hmarg i) (K i)
    · rw [← hρ i,hπ]
      apply Measure.AbsolutelyContinuous.mk
      intro t ht hz
      rw [Measure.smul_apply,Measure.finsetSum_apply] at hz
      have hZ := (mul_eq_zero.mp hz).resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
      exact (Finset.sum_eq_zero_iff.mp hZ) i (Finset.mem_univ _)
    · intro s hz
      exact tail i ((he i s).1 hz)
  have bne := hh.2.1 adm
  have hc := surplus_add_revenue hN P _ I _ (fun i => (bne.1 i).1)
  rw [hh.2.2.2,zero_add,show I.welfare _ = P.welMax from hh.2.2.1] at hc
  exact ⟨_,_,I,_,hPP,bne,hh.2.2.1,hc⟩
