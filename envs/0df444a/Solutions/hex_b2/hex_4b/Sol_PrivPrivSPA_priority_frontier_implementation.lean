-- Prove2me | solution 1 for PrivPrivSPA.priority_frontier_implementation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:05:42.877714+00:00
-- url     : https://prove2.me/submissions/d4047e53-8b10-43bf-b9c0-c93b74b0b8b1

import Theorems.hex_30.hex_6a.Thm_PrivPrivSPA_priority_signal_law
import Theorems.hex_8f.hex_ad.Thm_PrivPrivSPA_posterior_price_equilibrium
import Theorems.hex_aa.hex_15.Thm_PrivPrivSPA_uniform_ac_winner_signal
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
open MeasureTheory.Measure
variable {N : ℕ}
private lemma cell_kernel (a b : ℝ) (C : Measure (Fin N → ℝ)) (W : Fin N → Measure (Fin N → ℝ))
    [IsProbabilityMeasure C] [∀ i, IsProbabilityMeasure (W i)] :
    ∃ K : Kernel (Fin N → ℝ) (Fin N → ℝ), IsMarkovKernel K ∧
      (∀ s i, s ∈ shat a b i → K s = W i) ∧ (∀ s, (∀ i, s ∉ shat a b i) → K s = C) := by
  classical
  have hm (i : Fin N) : MeasurableSet (shat a b i) := by
    unfold shat IsUniqueTop
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
  let E := (⋃ i : Fin N, shat a b i)ᶜ
  have hE : MeasurableSet E := (MeasurableSet.iUnion hm).compl
  let B := Kernel.piecewise hE (Kernel.const _ C) 0
  let K := B + ∑ i, Kernel.piecewise (hm i) (Kernel.const _ (W i)) 0
  have win (s) (i) (h : s ∈ shat a b i) : K s = W i := by
    have hE' : s ∉ E := fun H => H (Set.mem_iUnion.mpr ⟨i,h⟩)
    dsimp only [K,B]
    rw [Kernel.add_apply,Kernel.finsetSum_apply,Finset.sum_eq_single i]
    · simp [Kernel.piecewise_apply,hE',h]
    · intro j _ hj
      have hn : s ∉ shat a b j := fun H => (h.2 j hj).not_gt (H.2 i hj.symm)
      simp [Kernel.piecewise_apply,hn]
    · simp
  have rest (s) (h : ∀ i, s ∉ shat a b i) : K s = C := by
    have hE' : s ∈ E := by simpa [E] using h
    simp [K,B,Kernel.add_apply,Kernel.finsetSum_apply,Kernel.piecewise_apply,hE',h]
  refine ⟨K,⟨fun s => ?_⟩,win,rest⟩
  by_cases h : ∃ i, s ∈ shat a b i
  · obtain ⟨i,hi⟩ := h
    rw [win s i hi]; infer_instance
  · rw [rest s (not_exists.mp h)]; infer_instance

private lemma uniform_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (uniformIoo a b) := by
  constructor
  simp [uniformIoo,Real.volume_Ioo,ENNReal.inv_mul_cancel,ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)]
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

private lemma truthful_law {N : ℕ} (c : ℝ) (s : Fin N → ℝ) :
    bidLaw (truthful N c) s = Measure.dirac (fun i => max 0 (min (s i) c)) := by
  classical
  unfold bidLaw
  apply Measure.pi_eq
  intro t ht
  simp only [truthful, Kernel.deterministic_apply]
  by_cases h : ∀ i, max 0 (min (s i) c) ∈ t i
  · rw [Measure.dirac_apply_of_mem]
    · simp [Measure.dirac_apply_of_mem (h _)]
    · exact fun i _ => h i
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
    simp only [Set.indicator_of_notMem (show (fun j => max 0 (min (s j) c)) ∉ Set.univ.pi t from
      fun H => hi (H i (Set.mem_univ i)))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Measure.dirac_apply' _ (ht i),hi]

private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

private lemma tail_of_mean (M : Measure (Fin N → ℝ)) [IsProbabilityMeasure M] (i : Fin N) (b : ℝ)
    (hi : Integrable (fun v : Fin N → ℝ => v i) M) (hb : b ≤ ∫ v, v i ∂M) : M {v | b ≤ v i} ≠ 0 := by
  intro hz
  have hlt : ∀ᵐ v ∂M, v i < b := (measure_eq_zero_iff_ae_notMem.mp hz).mono fun v hv => lt_of_not_ge hv
  have hnon := integral_nonneg_of_ae (hlt.mono fun v hv => sub_nonneg.mpr hv.le)
  have hzero : ∫ v, b - v i ∂M = 0 := by
    apply le_antisymm _ hnon
    rw [integral_sub (integrable_const _) hi,integral_const]; simpa using sub_nonpos.mpr hb
  have he := (integral_eq_zero_iff_of_nonneg_ae (hlt.mono fun v hv => sub_nonneg.mpr hv.le) ((integrable_const b).sub hi)).mp hzero
  obtain ⟨v,hv,he⟩ := (hlt.and he).exists
  exact hv.ne (sub_eq_zero.mp he).symm

private lemma own_tail (P : SymPrior N) (I : RealInfo P) (i : Fin N) (b : ℝ)
    (K : Kernel (Fin N → ℝ) (Fin N → ℝ)) [IsMarkovKernel K]
    (ν : Measure (Fin N → ℝ)) (hac : ν ≪ I.sigLaw)
    (hπ : I.π = (I.sigLaw ⊗ₘ K).map Prod.swap)
    (htail : ∀ᵐ s ∂ν, K s {v | b ≤ v i} ≠ 0) :
    ∀ᵐ t ∂ν.map (Function.eval i), I.ownPosterior i t (Set.Ici b) ≠ 0 := by
  let A := {t | I.ownPosterior i t (Set.Ici b) = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Ici) measurable_const
  have hz := own_zero_joint P I i b
  rw [hπ] at hz
  have H : ∀ᵐ sv ∂I.sigLaw ⊗ₘ K, sv.1 i ∈ A → sv.2 i < b := ae_of_ae_map measurable_swap.aemeasurable hz
  have hm : MeasurableSet {sv : (Fin N → ℝ) × (Fin N → ℝ) | sv.1 i ∈ A → sv.2 i < b} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurable_fst ((measurable_pi_apply (X := fun _ : Fin N => ℝ) i) hA)).compl.union
      (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const))
  apply (ae_map_iff (measurable_pi_apply i).aemeasurable hA.compl).mpr
  have : IsFiniteMeasure I.sigLaw := by unfold InfoStructure.sigLaw; infer_instance
  filter_upwards [Measure.AbsolutelyContinuous.ae_le hac ((Measure.ae_compProd_iff hm).mp H),htail] with s hs htail h
  exact htail (measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun v hv => not_le.mpr (hv h)))

private lemma comp_finset (K : Kernel (Fin N → ℝ) (Fin N → ℝ)) (V : Fin N → Measure (Fin N → ℝ)) (t : Finset (Fin N)) :
    K ∘ₘ (∑ i ∈ t, V i) = ∑ i ∈ t, K ∘ₘ V i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t h ih => simp [Finset.sum_insert h,Measure.comp_add,ih]

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (k : Fin N) (a b c p : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcP : c ≤ P.vbar) (hp : 0 ≤ p) (hp' : p < 1)
    (C : Measure (Fin N → ℝ)) (W : Fin N → Measure (Fin N → ℝ))
    [IsProbabilityMeasure C] [∀ i, IsProbabilityMeasure (W i)]
    (hprior : P.law = ENNReal.ofReal p • C + ENNReal.ofReal (1-p) • ((N:ℝ≥0∞)⁻¹ • ∑ i, W i))
    (hC : ∀ᵐ v ∂C, (∀ i j, v i = v j) ∧ ∀ i, v i ∈ Set.Icc 0 P.vbar)
    (hCmean : 0 < p → ∀ i, ∫ v, v i ∂C = c)
    (hW : ∀ i, ∀ᵐ v ∂W i, v i = maxv v ∧ ∀ j, v j ∈ Set.Icc 0 P.vbar)
    (hWmean : ∀ i, b ≤ ∫ v, v i ∂W i) (hLmean : ∀ i j, j ≠ i → (∫ v, v j ∂W i) ≤ a) :
    ∃ I : RealInfo P, I.IsPrivatePrivate ∧ I.IsBNE (truthful N P.vbar) ∧ I.IsEfficient (truthful N P.vbar) ∧
      I.revenue (truthful N P.vbar) =
        (1-p)*(∫ s, secmax s ∂Measure.pi (fun _ : Fin N => uniformIoo a b)) +
        p*(∫ s, ⨆ j : {j : Fin N // j ≠ k}, s j ∂Measure.pi (fun _ : Fin N => uniformIoo a b)) := by
  classical
  let U := uniformIoo a b
  let μ := Measure.pi (fun _ : Fin N => U)
  let T (s : Fin N → ℝ) := Function.update s k c
  let ν := μ.map T
  let l := ENNReal.ofReal (1-p)
  let w := ENNReal.ofReal p
  let α := (N:ℝ≥0∞)⁻¹
  let Ψ := l • μ + w • ν
  have hl : l ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp')).ne'
  have hα : α ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  obtain ⟨hν,hΨ,hprod,hH,hreg,hprice⟩ := priority_signal_law hN k a b c p hab hbc hp hp'.le
  change IsProbabilityMeasure ν at hν
  change IsProbabilityMeasure Ψ at hΨ
  change ∀ᵐ s ∂ν, _ at hH
  have : IsProbabilityMeasure U := uniform_prob hab
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hφ (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := phi_prob hab i
  obtain ⟨K,hK,win,rest⟩ := cell_kernel a b C W
  have hhi : ∀ᵐ s ∂ν, K s = C := hH.mono fun s hs => rest s (fun i h => (h.1 k).2.not_ge (hs.1 ▸ hbc.le))
  have hlo (i : Fin N) : ∀ᵐ s ∂phiWin a b i, K s = W i := (hreg i).mono fun s hs => win s i hs
  have hcomp {M V : Measure (Fin N → ℝ)} [IsProbabilityMeasure M]
      (h : ∀ᵐ s ∂M, K s = V) : K ∘ₘ M = V := by
    rw [Measure.comp_congr (η := Kernel.const _ V) (by simpa using h)]
    simp
  have hμ : μ = α • ∑ i, phiWin a b i := (average_phiWin hN a b hab).symm
  have hKV : K ∘ₘ Ψ = P.law := by
    rw [hprior,show Ψ=l • μ+w • ν from rfl,Measure.comp_add,Measure.comp_smul,Measure.comp_smul,
      hcomp hhi,hμ,Measure.comp_smul,comp_finset]
    simp only [fun i => hcomp (hlo i)]
    exact add_comm _ _
  let π := (Ψ ⊗ₘ K).map Prod.swap
  have hπp : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  let I : RealInfo P := ⟨π,hπp,by change (Measure.map Prod.swap _).fst = _; rw [Measure.fst_map_swap,Measure.snd_compProd,hKV]⟩
  have hsig : I.sigLaw = Ψ := Measure.snd_map_swap.trans (Measure.fst_compProd Ψ K)
  have hpost : postOf I.π =ᵐ[Ψ] K := by
    unfold postOf
    have he : I.π.map Prod.swap = Ψ ⊗ₘ K := by change (Measure.map Prod.swap _).map Prod.swap = _; simp [Measure.map_map measurable_swap measurable_swap,Function.comp_def]
    simp only [he]
    exact condKernel_compProd _ _
  let marg (j : Fin N) := if j=k then l • U + w • Measure.dirac c else U
  have inst (j : Fin N) : IsProbabilityMeasure (marg j) := by
    by_cases h : j=k
    · simp only [marg,if_pos h]; constructor
      simp [Measure.smul_apply,l,w,← ENNReal.ofReal_add (sub_nonneg.mpr hp'.le) hp]
    · simpa [marg,h] using (inferInstance : IsProbabilityMeasure U)
  have hψprod : Ψ = Measure.pi marg := hprod
  have hmarg (i : Fin N) : I.sigMarg i = marg i := by
    change I.π.map (Function.eval i ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd]
    change I.sigLaw.map _ = _
    rw [hsig,hψprod,(measurePreserving_eval _ i).map_eq]
  have hPP : I.IsPrivatePrivate := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((measurable_pi_apply i).comp measurable_snd).aemeasurable)).mpr
    change I.sigLaw = Measure.pi (fun i => I.sigMarg i)
    simp only [hsig,hmarg,hψprod]
  have both {Q : (Fin N → ℝ) → Prop} (H : ∀ i, ∀ᵐ s ∂phiWin a b i, Q s)
      (HC : 0 < p → ∀ᵐ s ∂ν, Q s) : ∀ᵐ s ∂Ψ, Q s := by
    rw [show Ψ=l • μ+w • ν from rfl,ae_add_measure_iff]
    constructor
    · apply ae_smul_measure
      rw [hμ,ae_ennreal_smul_measure_iff hα,ae_finsetSum_measure_iff]
      exact fun i _ => H i
    · by_cases h : 0 < p
      · exact ae_smul_measure (HC h) _
      · simp [w,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)]
  have hdomφ (i : Fin N) : phiWin a b i ≪ I.sigLaw := by
    rw [hsig]
    apply ae_le_iff_absolutelyContinuous.mp
    intro S hS
    change ∀ᵐ s ∂Ψ, s ∈ S at hS
    rw [show Ψ=l • μ+w • ν from rfl,ae_add_measure_iff,ae_ennreal_smul_measure_iff hl,hμ,
      ae_ennreal_smul_measure_iff hα,ae_finsetSum_measure_iff] at hS
    exact hS.1 i (Finset.mem_univ _)
  have hdomν (h : 0 < p) : ν ≪ I.sigLaw := by
    rw [hsig]; apply ae_le_iff_absolutelyContinuous.mp
    intro S hS
    change ∀ᵐ s ∂Ψ, s ∈ S at hS
    rw [show Ψ=l • μ+w • ν from rfl,ae_add_measure_iff,ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr h).ne'] at hS
    exact hS.2
  have joint : I.π = (I.sigLaw ⊗ₘ K).map Prod.swap := by rw [hsig]
  have hadm (i : Fin N) : I.BidRestricted i (truthful N P.vbar i) := by
    have hI : Integrable (fun v : Fin N → ℝ => v i) (W i) := (integrable_const P.vbar).mono'
      (measurable_pi_apply i).aestronglyMeasurable ((hW i).mono fun v h => (Real.norm_of_nonneg (h.2 i).1).trans_le (h.2 i).2)
    have ht := tail_of_mean (W i) i b hI (hWmean i)
    have hl' := own_tail P I i b K _ (hdomφ i) joint ((hlo i).mono fun s he => he ▸ ht)
    have hu := Measure.AbsolutelyContinuous.ae_le (uniform_ac_winner_signal a b hab i) hl'
    let good (t : ℝ) := (truthful N P.vbar i).κ t {y : ℝ | I.ownPosterior i t (Set.Ici y) = 0} = 0
    have hg (t : ℝ) (ht : t ∈ Set.Icc 0 P.vbar) (hy : I.ownPosterior i t (Set.Ici t) ≠ 0) : good t := by
      simp [good,truthful,Kernel.deterministic_apply,Measure.dirac_apply,min_eq_left ht.2,max_eq_right ht.1,hy]
    have gU : ∀ᵐ t ∂U, good t := by
      have hB : ∀ᵐ t ∂U, t ∈ Set.Ioo a b := ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
      filter_upwards [hu,hB] with t ht ht'
      exact hg t ⟨ha.trans ht'.1.le,ht'.2.le.trans (hbc.le.trans hcP)⟩ (fun hz => ht (measure_mono_null (Set.Ici_subset_Ici.mpr ht'.2.le) hz))
    change ∀ᵐ t ∂I.sigMarg i, good t
    rw [hmarg]
    by_cases hik : i=k
    · subst i
      simp only [marg,if_pos rfl,ae_add_measure_iff]
      refine ⟨ae_smul_measure gU _,?_⟩
      by_cases h : 0 < p
      · have hI' : Integrable (fun v : Fin N → ℝ => v k) C := (integrable_const P.vbar).mono'
          (measurable_pi_apply k).aestronglyMeasurable (hC.mono fun v h => (Real.norm_of_nonneg (h.2 k).1).trans_le (h.2 k).2)
        have htail := tail_of_mean C k c hI' (hCmean h k).ge
        have hh := own_tail P I k c K ν (hdomν h) joint (hhi.mono fun s he => he ▸ htail)
        obtain ⟨s,hs,hpos⟩ := (hH.and (ae_of_ae_map (measurable_pi_apply k).aemeasurable hh)).exists
        apply ae_smul_measure
        simpa using hg c ⟨ha.trans (hab.le.trans hbc.le),hcP⟩ (hs.1 ▸ hpos)
      · simp [w,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)]
    · simpa [marg,hik] using gU
  have props : ∀ᵐ s ∂Ψ, (∀ i, s i ∈ Set.Icc 0 P.vbar) ∧
      ∃ j, IsUniqueTop s j ∧ (∀ᵐ v ∂K s, v j = maxv v) ∧
      secmax s ≤ ∫ v, v j ∂K s ∧ ∀ i ≠ j, (∫ v, v i ∂K s) ≤ s j := by
    apply both
    · intro i
      filter_upwards [hreg i,hlo i] with s hs he
      rw [he]
      obtain ⟨j,hj⟩ := price_member hN s
      exact ⟨fun n => ⟨ha.trans (hs.1 n).1.le,(hs.1 n).2.le.trans (hbc.le.trans hcP)⟩,i,hs.2,
        (hW i).mono fun _ h => h.1,(hj.ge.trans (hs.1 j).2.le).trans (hWmean i),fun n hn => (hLmean i n hn).trans (hs.1 i).1.le⟩
    · intro hp0
      filter_upwards [hH,hhi] with s hs he
      rw [he]
      have hU : IsUniqueTop s k := fun j hj => hs.1 ▸ ((hs.2 j hj).2.trans hbc)
      have hB (j) : s j ∈ Set.Icc 0 c := by
        by_cases h : j=k
        · simpa [h,hs.1] using ha.trans (hab.le.trans hbc.le)
        · exact ⟨ha.trans (hs.2 j h).1.le,(hs.2 j h).2.le.trans hbc.le⟩
      obtain ⟨j,hj⟩ := price_member hN s
      refine ⟨fun i => ⟨(hB i).1,(hB i).2.trans hcP⟩,k,hU,?_,(hj.ge.trans (hB j).2).trans_eq (hCmean hp0 k).symm,
        fun i _ => (hCmean hp0 i).le.trans_eq hs.1.symm⟩
      filter_upwards [hC] with v hv
      let : Nonempty (Fin N) := ⟨k⟩
      obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := v)
      exact (hv.1 k j).trans hj
  have same {s : Fin N → ℝ} {i j : Fin N} (hi : IsUniqueTop s i) (hj : IsUniqueTop s j) : i=j := by
    by_contra h; exact (hi j (Ne.symm h)).not_gt (hj i h)
  have hbd : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar := hsig ▸ props.mono fun _ h => h.1
  obtain ⟨bne,eff⟩ := posterior_price_equilibrium hN P I
    (hsig ▸ props.mono fun _ h => ⟨h.2.choose,h.2.choose_spec.1⟩) hbd hadm
    (by rw [WinnerDominanceUniqueTop,hsig]; filter_upwards [props,hpost] with s hs he i hi _
        obtain ⟨j,hj,hW',_⟩ := hs.2
        obtain rfl := same hi hj
        rw [he]
        exact measure_eq_zero_iff_ae_notMem.mpr (hW'.mono fun v hv => not_lt.mpr hv.ge))
    (by rw [hsig]; filter_upwards [props,hpost] with s hs he i hi
        obtain ⟨j,hj,_,h1,h2⟩ := hs.2
        obtain rfl := same hi hj
        simpa only [interim,he] using And.intro h1 h2)
  refine ⟨I,hPP,bne,eff,?_⟩
  have hm : Measurable (@secmax N) := Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
  have hr : I.revenue (truthful N P.vbar) = ∫ s, secmax s ∂I.sigLaw := by
    rw [InfoStructure.sigLaw,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hbd] with t ht
    have he : (fun j => max 0 (min (t.2 j) P.vbar)) = t.2 := funext fun j => by rw [min_eq_left (ht j).2,max_eq_right (ht j).1]
    simp [truthful_law,he]
  have hB : ∀ᵐ s ∂μ, ∀ i, s i ∈ Set.Ioo a b := ae_all_iff.mpr fun i =>
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => U) (i := i) (ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _)
  have hiμ : Integrable secmax μ := by
    apply (integrable_const c).mono' hm.aestronglyMeasurable
    filter_upwards [hB] with s hs
    obtain ⟨j,hj⟩ := price_member hN s
    rw [← hj,Real.norm_of_nonneg (ha.trans (hs j).1.le)]
    exact (hs j).2.le.trans hbc.le
  have hiν : Integrable secmax ν := by
    apply (integrable_const c).mono' hm.aestronglyMeasurable
    filter_upwards [hH] with s hs
    obtain ⟨j,hj⟩ := price_member hN s
    rw [← hj]
    by_cases h : j=k
    · simp [h,hs.1,Real.norm_of_nonneg (ha.trans (hab.le.trans hbc.le))]
    · rw [Real.norm_of_nonneg (ha.trans (hs.2 j h).1.le)]
      exact (hs.2 j h).2.le.trans hbc.le
  rw [hr,hsig,show Ψ=l • μ+w • ν from rfl,integral_add_measure (hiμ.smul_measure ENNReal.ofReal_ne_top) (hiν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure]
  change _ + w.toReal • (∫ s, secmax s ∂ν) = _
  rw [show (∫ s, secmax s ∂ν) = _ from hprice]
  simp [l,w,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (sub_nonneg.mpr hp'.le),U,μ]
