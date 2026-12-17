-- Prove2me | solution 1 for PrivPrivSPA.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:41:10.542321+00:00
-- url     : https://prove2.me/submissions/3ee9085f-529f-473a-a075-9acd77d684e2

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

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧
      ∀ i : Fin N, ∃ (ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ))) (_ : IsProbabilityMeasure ρ),
        ρ (winSet i ×ˢ sbar a b i)ᶜ = 0 ∧
        ρ.map Prod.fst = tieWeightedLaw P i ∧
        ρ.map Prod.snd = phiWin a b i ∧
        (∀ᵐ s ∂(phiWin a b i), interim (postOf ρ) s i = secmax s) ∧
        (∀ᵐ s ∂(phiWin a b i), s ∈ shat a b i →
          ∀ j, WDAt (postOf ρ s) s j ∧ NRWAt (postOf ρ s) s j) := by
  obtain ⟨a,b,ha,hab,hb,H⟩ := local_winner_kernels hN P hP
  refine ⟨a,b,ha,hab,hb,?_⟩
  intro i
  obtain ⟨_,K,hK,hμ,he,hm⟩ := H i
  obtain ⟨ρ,hp,_,hrest⟩ := local_joint P hab i K hμ he hm
  exact ⟨ρ,hp,hrest⟩
