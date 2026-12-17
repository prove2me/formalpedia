-- Prove2me | solution 1 for PrivPrivSPA.common_value_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:17:24.624318+00:00
-- url     : https://prove2.me/submissions/82f17985-bf0a-41ef-bcb1-1855d3ff8667

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions

namespace PriceProof
open PrivPrivSPA

theorem min_pair_le_secmax {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    min (b i) (b j) ≤ secmax b := by
  let : Nonempty (Fin N) := ⟨i⟩
  apply le_ciInf
  intro k
  have upper (l : Fin N) (hl : l ≠ k) :
      b l ≤ ⨆ x : {x : Fin N // x ≠ k}, b x :=
    le_ciSup (Finite.bddAbove_range (fun x : {x : Fin N // x ≠ k} => b x)) (⟨l, hl⟩ : {x : Fin N // x ≠ k})
  by_cases h : i = k
  · subst k
    exact (min_le_right _ _).trans (upper j hij.symm)
  · exact (min_le_left _ _).trans (upper i h)
end PriceProof
open PriceProof (min_pair_le_secmax)

namespace AccountingProof
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped BigOperators
private lemma maxMeas {N : ℕ} : Measurable (@maxv N) := by
  exact Measurable.iSup fun i => measurable_pi_apply i
private lemma secMeas {N : ℕ} : Measurable (@secmax N) := by
  exact Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
private lemma allocMeas {N : ℕ} (i : Fin N) : Measurable (fun b => alloc b i) := by
  classical
  have hm (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) maxMeas
  have hn : Measurable (fun b : Fin N → ℝ => (numMax b : ℝ)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hm j) measurable_const measurable_const
  exact (hn.inv).ite (hm i) measurable_const
private lemma alloc_sum {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) :
    ∑ i, alloc b i = 1 := by
  classical
  have ht : (Finset.univ.filter (fun i => b i = maxv b)).Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := b)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hn : numMax b ≠ 0 := ht.card_pos.ne'
  simp only [alloc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (numMax b : ℝ) * _ = 1
  simp [hn]
private lemma alloc_bounds {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alloc b i ∧ alloc b i ≤ 1 := by
  have h (j) : 0 ≤ alloc b j := by unfold alloc; split <;> positivity
  exact ⟨h i, (Finset.single_le_sum (f := fun j => alloc b j) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq (alloc_sum b)⟩
section
variable {N : ℕ} {P : SymPrior N} {S : Fin N → Type} [∀ i, MeasurableSpace (S i)]
private lemma bid_meas (σ : (i : Fin N) → MixedStrategy (S i)) : Measurable (bidLaw σ) := by
  have (s : (i : Fin N) → S i) : IsProbabilityMeasure (bidLaw σ s) := by
    unfold bidLaw
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [bidLaw, Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => ((σ i).κ.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

open scoped ProbabilityTheory
private noncomputable def mixedKernel (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) :
    Kernel ((Fin N → ℝ) × ((i : Fin N) → S i)) (Fin N → ℝ) :=
  ⟨fun p => bidLaw σ p.2, (bid_meas σ).comp measurable_snd⟩
private instance (I : InfoStructure P S) (σ : (i : Fin N) → MixedStrategy (S i)) :
    IsMarkovKernel (mixedKernel I σ) := ⟨fun p => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

end

theorem surplus_add_revenue {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N)
    (S : Fin N → Type) [∀ i, MeasurableSpace (S i)] (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) (hσ : ∀ i, InBidSpace P.vbar (σ i)) :
    I.surplus σ + I.revenue σ = I.welfare σ := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let Ω := ((Fin N → ℝ) × ((i : Fin N) → S i)) × (Fin N → ℝ)
  let μ := I.π ⊗ₘ mixedKernel I σ
  let V (p : Ω) := p.1.1
  have hV : Measurable V := measurable_fst.comp measurable_fst
  have hmap : μ.map V = P.law := by
    change μ.map (Prod.fst ∘ Prod.fst) = P.law
    rw [← Measure.map_map measurable_fst measurable_fst]
    change μ.fst.map Prod.fst = _
    rw [Measure.fst_compProd]
    exact I.fst_eq
  let b (p : Ω) (i : Fin N) := max 0 (min (p.2 i) P.vbar)
  let q (p : Ω) := secmax (b p)
  let u (i : Fin N) (p : Ω) := alloc (b p) i * (V p i - q p)
  have hb : Measurable b := measurable_pi_lambda _ fun i =>
    measurable_const.max (((measurable_pi_apply i).comp measurable_snd).min measurable_const)
  have hq : Measurable q := secMeas.comp hb
  have hu (i) : Measurable (u i) := ((allocMeas i).comp hb).mul
    (((measurable_pi_apply i).comp hV).sub hq)
  have hc := P.V_subset P.vbar_isGreatest.1
  have hbds (p : Ω) (i) : b p i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans hc.2)⟩
  have hqb (p : Ω) : q p ∈ Set.Icc (0 : ℝ) 1 := by
    have coord (i : Fin N) : Nonempty {j : Fin N // j ≠ i} := by
      have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
      obtain ⟨j,hj⟩ := exists_ne i
      exact ⟨⟨j,hj⟩⟩
    have remB (i : Fin N) : (⨆ j : {j : Fin N // j ≠ i}, b p j) ∈ Set.Icc (0:ℝ) 1 := by
      let ⟨j⟩ := coord i
      exact ⟨(hbds p j).1.trans (le_ciSup (Finite.bddAbove_range (fun k : {j : Fin N // j ≠ i} => b p k)) j),
        ciSup_le fun k => (hbds p k).2⟩
    obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, b p j)
    change (⨅ i : Fin N, ⨆ j : {j : Fin N // j ≠ i}, b p j) ∈ _
    rw [← hi]
    exact remB i
  have hv : ∀ᵐ p ∂μ, ∀ i, V p i ∈ Set.Icc (0 : ℝ) 1 := by
    have hs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := by
      apply ae_iff.mpr
      exact (P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right
    rw [← hmap] at hs
    filter_upwards [ae_of_ae_map hV.aemeasurable hs] with p hp i
    exact P.V_subset (P.support_subset _ hp i)
  have hui (i) : Integrable (u i) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hu i).aestronglyMeasurable
    filter_upwards [hv] with p hp
    change |alloc (b p) i * (V p i - q p)| ≤ 1
    rw [abs_mul,abs_of_nonneg (alloc_bounds _ _).1]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(hp i).1,(hqb p).2],by linarith [(hp i).2,(hqb p).1]⟩
  have clip (p : (Fin N → ℝ) × ((i : Fin N) → S i)) : ∀ᵐ x ∂bidLaw σ p.2, b (p,x) = x := by
    have hall (j : Fin N) : ∀ᵐ x ∂bidLaw σ p.2, x j ∈ Set.Icc 0 P.vbar :=
      Measure.tendsto_eval_ae_ae (μ := fun k => (σ k).κ (p.2 k)) (i := j) (ae_iff.mpr (hσ j (p.2 j)))
    filter_upwards [ae_all_iff.mpr hall] with x hx
    exact funext fun j => by
      change max 0 (min (x j) P.vbar) = x j
      rw [min_eq_left (hx j).2, max_eq_right (hx j).1]
  have hU : I.surplus σ = ∫ p, ∑ i, u i p ∂μ := by
    rw [InfoStructure.surplus,integral_finsetSum _ (fun i _ => hui i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.integral_compProd (hui i)]
    unfold InfoStructure.bidderSurplus
    apply integral_congr_ae
    filter_upwards with p
    apply integral_congr_ae
    filter_upwards [clip p] with x he
    simp [u,q,he,V]

  have hqi : Integrable q μ := (integrable_const (1 : ℝ)).mono' hq.aestronglyMeasurable
    (.of_forall fun p => (Real.norm_of_nonneg (hqb p).1).trans_le (hqb p).2)
  have hR : I.revenue σ = ∫ p, q p ∂μ := by
    rw [Measure.integral_compProd hqi]
    apply integral_congr_ae
    filter_upwards with p
    apply integral_congr_ae
    filter_upwards [clip p] with x he
    simp [q,he]
  rw [hU, hR, ← integral_add (integrable_finsetSum _ fun i _ => hui i) hqi,
    Measure.integral_compProd (f := fun a => (∑ i, u i a) + q a) ((integrable_finsetSum Finset.univ fun i _ => hui i).add hqi)]
  apply integral_congr_ae
  filter_upwards with p
  apply integral_congr_ae
  filter_upwards [clip p] with x he
  change (∑ i, u i (p,x)) + q (p,x) = ∑ i, alloc x i * p.1 i
  simp only [u,q,V,he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,alloc_sum,one_mul,sub_add_cancel]
end AccountingProof
open AccountingProof (surplus_add_revenue)

namespace PosteriorProof
open PrivPrivSPA MeasureTheory ProbabilityTheory
variable {N : ℕ} {P : SymPrior N}
private instance (I : RealInfo P) : IsProbabilityMeasure I.sigLaw := by
  unfold InfoStructure.sigLaw
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
private instance (I : RealInfo P) : IsMarkovKernel (postOf I.π) := by unfold postOf; infer_instance
private lemma disintegration (I : RealInfo P) :
    I.sigLaw ⊗ₘ postOf I.π = I.π.map Prod.swap := by
  have he : (I.π.map Prod.swap).fst = I.sigLaw := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [← he,postOf,Measure.disintegrate]

private lemma posterior_bounds (I : RealInfo P) :
    ∀ᵐ s ∂I.sigLaw, ∀ᵐ v ∂postOf I.π s, ∀ i, v i ∈ Set.Icc (0:ℝ) 1 := by
  have hs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  rw [← I.fst_eq] at hs
  apply Measure.ae_ae_of_ae_compProd (p := fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1)
  rw [disintegration]
  apply (ae_map_iff measurable_swap.aemeasurable ?_).mpr
  swap
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs] with p hp i
  exact P.V_subset (P.support_subset _ hp i)

private lemma maxMeas {N : ℕ} : Measurable (@maxv N) := by
  exact Measurable.iSup fun i => measurable_pi_apply i
private lemma secMeas {N : ℕ} : Measurable (@secmax N) := by
  exact Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
private lemma allocMeas {N : ℕ} (i : Fin N) : Measurable (fun b => alloc b i) := by
  classical
  have hm (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) maxMeas
  have hn : Measurable (fun b : Fin N → ℝ => (numMax b : ℝ)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hm j) measurable_const measurable_const
  exact (hn.inv).ite (hm i) measurable_const
private lemma alloc_sum {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) :
    ∑ i, alloc b i = 1 := by
  classical
  have ht : (Finset.univ.filter (fun i => b i = maxv b)).Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := b)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hn : numMax b ≠ 0 := ht.card_pos.ne'
  simp only [alloc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (numMax b : ℝ) * _ = 1
  simp [hn]
private lemma alloc_bounds {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alloc b i ∧ alloc b i ≤ 1 := by
  have h (j) : 0 ≤ alloc b j := by unfold alloc; split <;> positivity
  exact ⟨h i, (Finset.single_le_sum (f := fun j => alloc b j) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq (alloc_sum b)⟩
section
variable {N : ℕ} {P : SymPrior N} {S : Fin N → Type} [∀ i, MeasurableSpace (S i)]
private lemma bid_meas (σ : (i : Fin N) → MixedStrategy (S i)) : Measurable (bidLaw σ) := by
  have (s : (i : Fin N) → S i) : IsProbabilityMeasure (bidLaw σ s) := by
    unfold bidLaw
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [bidLaw, Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => ((σ i).κ.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

end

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

private lemma unique_ae {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (I : RealInfo P)
    (hind : I.IsPrivatePrivate) (hat : ∀ i, NullSingletonClass (I.sigMarg i)) :
    ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hpair (i j : Fin N) : ∀ᵐ p ∂I.π, i ≠ j → p.2 i ≠ p.2 j := by
    by_cases hij : i = j
    · simp [hij]
    · have hprod : ∀ᵐ z ∂(I.sigMarg i).prod (I.sigMarg j), z.1 ≠ z.2 := by
        have : IsFiniteMeasure (I.sigMarg j) := by unfold InfoStructure.sigMarg; infer_instance
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
        filter_upwards with x
        filter_upwards [(I.sigMarg j).ae_ne x] with y hy using Ne.symm hy
      have eq := (hind.indepFun hij).map_prod_eq_prod_map_map
        (((measurable_pi_apply i).comp measurable_snd).aemeasurable)
        (((measurable_pi_apply j).comp measurable_snd).aemeasurable)
      change _ = (I.sigMarg i).prod (I.sigMarg j) at eq
      rw [← eq] at hprod
      filter_upwards [ae_of_ae_map (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd)).aemeasurable hprod] with p hp using fun _ => hp
  have hdist : ∀ᵐ s ∂I.sigLaw, ∀ i j, i ≠ j → s i ≠ s j := by
    apply (ae_map_iff measurable_snd.aemeasurable ?_).mpr
    · exact ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  filter_upwards [hdist] with s hs
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := s)
  exact ⟨i,fun j hj => lt_of_le_of_ne ((le_ciSup (Finite.bddAbove_range s) j).trans_eq hi.symm) (hs j i hj)⟩
private lemma deviation_bound {N : ℕ} (hN : 2 ≤ N) (s d : Fin N → ℝ) (i : Fin N)
    (hother : ∀ j ≠ i, d j = s j) (x : ℝ) (hx : x ≤ secmax s) :
    alloc d i * (x - secmax d) ≤ 0 := by
  classical
  by_cases hi : d i = maxv d
  · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨k,hk⟩ := exists_ne i
    let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
    have hs : secmax s ≤ s j := by
      rw [hj]
      exact ciInf_le (Finite.bddBelow_range (fun t : Fin N => ⨆ j : {j : Fin N // j ≠ t}, s j)) i
    have hd : d j ≤ d i := hi ▸ le_ciSup (Finite.bddAbove_range d) (j : Fin N)
    have H := min_pair_le_secmax d (j : Fin N) i j.2
    rw [min_eq_left hd,hother _ j.2] at H
    exact mul_nonpos_of_nonneg_of_nonpos (by simp [alloc,hi]) (sub_nonpos.mpr (hx.trans (hs.trans H)))
  · simp [alloc,hi]

private lemma integrate_post_bids (I : RealInfo P) (σ : (i : Fin N) → MixedStrategy ℝ)
    (f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ s v, (∀ i, v i ∈ Set.Icc 0 1) → ∀ᵐ d ∂bidLaw σ s, ‖f (v,d)‖ ≤ C) :
    (∫ p, ∫ d, f (p.1,d) ∂bidLaw σ p.2 ∂I.π) =
    ∫ s, ∫ d, ∫ v, f (v,d) ∂postOf I.π s ∂bidLaw σ s ∂I.sigLaw := by
  let K : Kernel ((Fin N → ℝ) × (Fin N → ℝ)) (Fin N → ℝ) :=
    ⟨fun z => bidLaw σ z.1, (bid_meas σ).comp measurable_fst⟩
  let : IsMarkovKernel K := ⟨fun z => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  let F (z : (Fin N → ℝ) × (Fin N → ℝ)) := ∫ d, f (z.2,d) ∂K z
  have hF : StronglyMeasurable F := StronglyMeasurable.integral_kernel_prod_right' (κ := K)
    ((hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable)
  have hmu : ∀ᵐ z ∂(I.sigLaw ⊗ₘ postOf I.π), ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1 := by
    apply Measure.ae_compProd_of_ae_ae _ (posterior_bounds I)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
  have hInt : Integrable F (I.sigLaw ⊗ₘ postOf I.π) := by
    apply (integrable_const C).mono' hF.aestronglyMeasurable
    filter_upwards [hmu] with z hz
    simpa [F,Measure.real_def] using
      (norm_integral_le_of_norm_le_const (μ := K z) (hC z.1 z.2 hz))
  calc
    _ = ∫ z, F z ∂(I.π.map Prod.swap) := (integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ s, ∫ v, F (s,v) ∂postOf I.π s ∂I.sigLaw := by rw [← disintegration,Measure.integral_compProd hInt]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [posterior_bounds I] with s hs
      let : IsProbabilityMeasure (bidLaw σ s) := by unfold bidLaw; infer_instance
      apply integral_integral_swap (μ := postOf I.π s) (ν := bidLaw σ s) (f := fun v d => f (v,d))
      apply (integrable_const C).mono' hf.aestronglyMeasurable
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).mpr
      filter_upwards [hs] with v hv using hC s v hv

private lemma payoff_post (hN : 2 ≤ N) (I : RealInfo P) (σ : Fin N → MixedStrategy ℝ)
    (hσ : ∀ i, InBidSpace P.vbar (σ i)) (i : Fin N) :
    I.bidderSurplus σ i = ∫ s, ∫ d, alloc d i * (interim (postOf I.π) s i - secmax d)
      ∂bidLaw σ s ∂I.sigLaw := by
  let : Nonempty (Fin N) := ⟨i⟩
  let f (z : (Fin N → ℝ) × (Fin N → ℝ)) := alloc z.2 i * (z.1 i - secmax z.2)
  have hf : Measurable f := ((allocMeas i).comp measurable_snd).mul
    (((measurable_pi_apply i).comp measurable_fst).sub (secMeas.comp measurable_snd))
  trans ∫ s, ∫ d, ∫ v, f (v,d) ∂postOf I.π s ∂bidLaw σ s ∂I.sigLaw
  · apply integrate_post_bids I σ f hf 1
    intro s v hv
    have hall (j : Fin N) : ∀ᵐ d ∂bidLaw σ s, d j ∈ Set.Icc 0 P.vbar :=
      Measure.tendsto_eval_ae_ae (μ := fun k => (σ k).κ (s k)) (i := j) (ae_iff.mpr (hσ j (s j)))
    filter_upwards [ae_all_iff.mpr hall] with d hd
    obtain ⟨k,hk⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin N => ⨆ j : {j : Fin N // j ≠ k}, d j)
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨l,hl⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨l,hl⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ k} => d j)
    have he : secmax d = d j := (hj.trans hk).symm
    change |alloc d i * (v i - secmax d)| ≤ 1
    rw [abs_mul, abs_of_nonneg (alloc_bounds _ _).1,he]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(hv i).1,(hd j).2,(P.V_subset P.vbar_isGreatest.1).2],
      by linarith [(hv i).2,(hd j).1]⟩
  · apply integral_congr_ae
    filter_upwards [posterior_bounds I] with s hs
    apply integral_congr_ae
    filter_upwards with d
    have hi : Integrable (fun v : Fin N → ℝ => v i) (postOf I.π s) := by
      apply (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable
      filter_upwards [hs] with v hv using (Real.norm_of_nonneg (hv i).1).trans_le (hv i).2
    simp [f,integral_const_mul,integral_sub hi (integrable_const _),interim]

private lemma unique_eq {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    s k = maxv s ∧ ∀ i, s i = maxv s → i = k := by
  let : Nonempty (Fin N) := ⟨k⟩
  have hk : s k = maxv s := le_antisymm (le_ciSup (Finite.bddAbove_range s) k)
    (ciSup_le fun j => by
      by_cases h : j = k
      · simp [h]
      · exact (hu j h).le)
  refine ⟨hk, fun i hi => ?_⟩
  by_contra h
  exact (hu i h).ne (hi.trans hk.symm)

private lemma efficient_wd (I : RealInfo P)
    (huniq : ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i)
    (hbid : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar)
    (hwd : WinnerDominanceUniqueTop I) : I.IsEfficient (truthful N P.vbar) := by
  classical
  have ha : ∀ᵐ z ∂(I.sigLaw ⊗ₘ postOf I.π), ∑ i, alloc z.1 i * z.2 i = maxv z.2 := by
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ((allocMeas i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)) (maxMeas.comp measurable_snd)
    filter_upwards [huniq,hwd] with s hs hw
    obtain ⟨k,hk⟩ := hs
    let : Nonempty (Fin N) := ⟨k⟩
    obtain ⟨hm,honly⟩ := unique_eq hk
    have hz := hw k hk hm
    have hv : ∀ᵐ v ∂postOf I.π s, ¬ v k < maxv v := ae_iff.mpr (by
      convert hz using 2
      ext v
      simp)
    filter_upwards [hv] with v hv
    calc
      _ = ∑ i, alloc s i * maxv v := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : s i = maxv s
        · obtain rfl := honly i h
          exact congrArg (alloc s i * ·) (le_antisymm (le_ciSup (Finite.bddAbove_range v) i) (le_of_not_gt hv))
        · simp [alloc,h]
      _ = _ := by rw [← Finset.sum_mul, alloc_sum, one_mul]
  rw [disintegration] at ha
  unfold InfoStructure.IsEfficient InfoStructure.welfare SymPrior.welMax
  rw [← I.fst_eq,integral_map measurable_fst.aemeasurable maxMeas.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_map measurable_swap.aemeasurable ha,
    ae_of_ae_map measurable_snd.aemeasurable hbid] with p hp hb
  have clip : (fun j => max 0 (min (p.2 j) P.vbar)) = p.2 := funext fun j => by
    rw [min_eq_left (hb j).2,max_eq_right (hb j).1]
  simp only [truthful_law, clip,integral_dirac]
  exact hp

private lemma unique_alloc {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    alloc s k = 1 := by
  classical
  obtain ⟨hk,honly⟩ := unique_eq hu
  have h : Finset.univ.filter (fun i => s i = maxv s) = {k} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨honly j,fun e => e ▸ hk⟩
  simp [alloc,hk,numMax,h]

private lemma weak_point {N : ℕ} (hN : 2 ≤ N) (s d : Fin N → ℝ) (i k : Fin N)
    (hu : IsUniqueTop s k) (hd : ∀ j ≠ i, d j = s j) (x : ℝ)
    (hwin : i = k → secmax s ≤ x) (hlose : i ≠ k → x ≤ s k) :
    alloc d i * (x-secmax d) ≤ alloc s i * (x-secmax s) := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨k',hk'⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k',hk'⟩⟩
  let r := ⨆ j : {j : Fin N // j ≠ i}, s j
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  change s j = r at hj
  have hr (l : Fin N) (hl : l ≠ i) : s l ≤ r := le_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ i} => s j)) (⟨l,hl⟩ : {l : Fin N // l ≠ i})
  have hprice (z : Fin N → ℝ) (hz : ∀ l ≠ i, z l = s l) (ht : z i = maxv z) :
      secmax z = r := by
    have hd' : z j ≤ z i := ht ▸ le_ciSup (Finite.bddAbove_range z) (j : Fin N)
    have hmin := min_pair_le_secmax z (j:Fin N) i j.2
    rw [min_eq_left hd',hz _ j.2,hj] at hmin
    refine le_antisymm ((ciInf_le (Finite.bddBelow_range (fun t : Fin N => ⨆ l : {l : Fin N // l ≠ t}, z l)) i).trans ?_) hmin
    exact ciSup_le fun l => (hz l l.2).le.trans (hr l l.2)
  have hpay (z : Fin N → ℝ) (hz : ∀ l ≠ i, z l = s l) :
      alloc z i * (x-secmax z) = alloc z i * (x-r) := by
    by_cases h : z i = maxv z
    · rw [hprice z hz h]
    · simp [alloc,h]
  rw [hpay d hd,hpay s (fun _ _ => rfl)]
  by_cases hi : i=k
  · subst k
    have hx : 0 ≤ x-r := sub_nonneg.mpr ((hprice s (fun _ _ => rfl) (unique_eq hu).1) ▸ hwin rfl)
    rw [unique_alloc hu,one_mul]
    exact mul_le_of_le_one_left hx (alloc_bounds d i).2
  · have hsi : s i ≠ maxv s := fun h => hi ((unique_eq hu).2 i h)
    have hrk : r = s k := le_antisymm (ciSup_le fun l => by
      by_cases h : (l : Fin N) = k
      · simp [h]
      · exact (hu l h).le) (hr k (Ne.symm hi))
    have hx : x-r ≤ 0 := sub_nonpos.mpr (hrk ▸ hlose hi)
    rw [show alloc s i = 0 by simp [alloc,hsi],zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (alloc_bounds d i).1 hx
private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

private lemma compare_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (Q : Kernel X Y) [IsMarkovKernel Q]
    (F : X × Y → ℝ) (hF : Measurable F) (G : X → ℝ) (hG : Measurable G)
    (h1 : ∀ᵐ s ∂ν, ∀ᵐ d ∂Q s, ‖F (s,d)‖ ≤ 1) (h2 : ∀ᵐ s ∂ν, ‖G s‖ ≤ 1)
    (hle : ∀ᵐ s ∂ν, ∀ᵐ d ∂Q s, F (s,d) ≤ G s) :
    (∫ s, ∫ d, F (s,d) ∂Q s ∂ν) ≤ ∫ s, G s ∂ν ∧
    ((∫ s, ∫ d, F (s,d) ∂Q s ∂ν) = ∫ s, G s ∂ν → ∀ᵐ s ∂ν, ∀ᵐ d ∂Q s, F (s,d) = G s) := by
  have hi : ∀ᵐ s ∂ν, Integrable (fun d => F (s,d)) (Q s) := h1.mono fun s hs =>
    (integrable_const (1:ℝ)).mono' ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) hs
  have hI : Integrable (fun s => ∫ d, F (s,d) ∂Q s) ν := by
    apply (integrable_const (1:ℝ)).mono' (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := Q)).aestronglyMeasurable
    exact h1.mono fun s hs => by simpa [Measure.real_def] using norm_integral_le_of_norm_le_const hs
  have hJ := (integrable_const (μ := ν) (1:ℝ)).mono' hG.aestronglyMeasurable h2
  have hl : (fun s => ∫ d, F (s,d) ∂Q s) ≤ᵐ[ν] G := by
    filter_upwards [hi,hle] with s hs hh
    simpa using integral_mono_ae hs (integrable_const (G s)) hh
  refine ⟨integral_mono_ae hI hJ hl,fun he => ?_⟩
  filter_upwards [(integral_eq_iff_of_ae_le hI hJ hl).mp he,hi,hle] with s hs hsi hle'
  exact (integral_eq_iff_of_ae_le hsi (integrable_const (G s)) hle').mp (by simpa using hs)


theorem posterior_price_equilibrium {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (I : RealInfo P)
    (huniq : ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i)
    (hbd : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar)
    (hadm : ∀ i, I.BidRestricted i (truthful N P.vbar i)) (hWD : WinnerDominanceUniqueTop I)
    (hmean : ∀ᵐ s ∂I.sigLaw, ∀ k, IsUniqueTop s k →
      secmax s ≤ interim (postOf I.π) s k ∧ ∀ j ≠ k, interim (postOf I.π) s j ≤ s k) :
    I.IsBNE (truthful N P.vbar) ∧ I.IsEfficient (truthful N P.vbar) := by
  classical
  refine ⟨⟨?_,?_⟩,efficient_wd I huniq hbd hWD⟩
  · intro i
    refine ⟨?_,hadm i⟩
    intro t
    have hmem : max 0 (min t P.vbar) ∈ Set.Icc (0:ℝ) P.vbar := ⟨le_max_left _ _,max_le (P.V_subset P.vbar_isGreatest.1).1 (min_le_right _ _)⟩
    simp [truthful,Kernel.deterministic_apply,Measure.dirac_apply',hmem]
  intro i τ hτ
  let : Nonempty (Fin N) := ⟨i⟩
  let σ := truthful N P.vbar
  let δ := Function.update σ i τ
  let Q : Kernel (Fin N → ℝ) (Fin N → ℝ) := ⟨bidLaw δ,bid_meas δ⟩
  let : IsMarkovKernel Q := ⟨fun s => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  let x (s : Fin N → ℝ) := interim (postOf I.π) s i
  have hx : Measurable x := ((measurable_pi_apply (X := fun _ : Fin N => ℝ) i).stronglyMeasurable.integral_kernel (κ := postOf I.π)).measurable
  let F (z : (Fin N → ℝ) × (Fin N → ℝ)) := alloc z.2 i * (x z.1-secmax z.2)
  let G (s : Fin N → ℝ) := alloc s i * (x s-secmax s)
  have hF : Measurable F := ((allocMeas i).comp measurable_snd).mul ((hx.comp measurable_fst).sub (secMeas.comp measurable_snd))
  have hG : Measurable G := (allocMeas i).mul (hx.sub secMeas)
  have ht (j : Fin N) : InBidSpace P.vbar (σ j) := by
    intro t
    have hmem : max 0 (min t P.vbar) ∈ Set.Icc (0:ℝ) P.vbar := ⟨le_max_left _ _,max_le (P.V_subset P.vbar_isGreatest.1).1 (min_le_right _ _)⟩
    simp [σ,truthful,Kernel.deterministic_apply,Measure.dirac_apply',hmem]
  have hδ (j : Fin N) : InBidSpace P.vbar (δ j) := by
    by_cases h : j = i
    · subst j; simpa [δ] using hτ.1
    · simpa [δ,h] using ht j
  have hpay : I.bidderSurplus δ i = ∫ s, ∫ d, F (s,d) ∂Q s ∂I.sigLaw := payoff_post hN I δ hδ i
  have htruth : I.bidderSurplus σ i = ∫ s, G s ∂I.sigLaw := by
    rw [payoff_post hN I _ ht]
    apply integral_congr_ae
    filter_upwards [hbd] with s hs
    have he : (fun j => max 0 (min (s j) P.vbar)) = s := funext fun j => by rw [min_eq_left (hs j).2,max_eq_right (hs j).1]
    simp [σ,truthful_law,he,G,x]
  have xbd : ∀ᵐ s ∂I.sigLaw, x s ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [posterior_bounds I] with s hs
    have hi : Integrable (fun v : Fin N → ℝ => v i) (postOf I.π s) := (integrable_const (1:ℝ)).mono'
      (measurable_pi_apply i).aestronglyMeasurable (hs.mono fun v h => (Real.norm_of_nonneg (h i).1).trans_le (h i).2)
    refine ⟨integral_nonneg_of_ae (hs.mono fun v h => (h i).1),?_⟩
    simpa [x,interim] using integral_mono_ae hi (integrable_const (1:ℝ)) (hs.mono fun v h => (h i).2)
  have bound (s d : Fin N → ℝ) (hs : x s ∈ Set.Icc (0:ℝ) 1) (hd : ∀ j, d j ∈ Set.Icc 0 P.vbar) : ‖F (s,d)‖ ≤ 1 := by
    obtain ⟨k,hk⟩ := price_member hN d
    change |alloc d i * (x s-secmax d)| ≤ 1
    rw [abs_mul,abs_of_nonneg (alloc_bounds _ _).1,← hk]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [hs.1,(hd k).2,(P.V_subset P.vbar_isGreatest.1).2],by linarith [hs.2,(hd k).1]⟩
  have hdB (s : Fin N → ℝ) : ∀ᵐ d ∂Q s, ∀ j, d j ∈ Set.Icc 0 P.vbar := ae_all_iff.mpr fun j =>
    Measure.tendsto_eval_ae_ae (μ := fun k => (δ k).κ (s k)) (i := j) (ae_iff.mpr (hδ j (s j)))
  have hOther {s : Fin N → ℝ} (hs : ∀ j, s j ∈ Set.Icc 0 P.vbar) :
      ∀ᵐ d ∂Q s, ∀ j ≠ i, d j = s j := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : j=i
    · simp [h]
    · have H : ∀ᵐ d ∂Q s, d j = s j := by
        apply Measure.tendsto_eval_ae_ae (μ := fun k => (δ k).κ (s k)) (i := j) (U := {t | t = s j})
        simp [δ,σ,h,truthful,Kernel.deterministic_apply,min_eq_left (hs j).2,max_eq_right (hs j).1]
      exact H.mono fun d hd _ => hd

  have point : ∀ᵐ s ∂I.sigLaw, ∀ᵐ d ∂Q s, F (s,d) ≤ G s := by
    filter_upwards [huniq,hbd,hmean] with s hq hb hm
    obtain ⟨k,hk⟩ := hq
    filter_upwards [hOther hb] with d hd
    exact weak_point hN s d i k hk hd _ (by rintro rfl; exact (hm i hk).1) (fun h => (hm k hk).2 i h)
  have C := compare_kernel I.sigLaw Q F hF G hG
    (xbd.mono fun s hs => (hdB s).mono fun d hd => bound s d hs hd)
    (by filter_upwards [xbd,hbd] with s h hb using bound s s h hb)
    point
  exact hpay.trans_le (C.1.trans_eq htruth.symm)
end PosteriorProof
open PosteriorProof (posterior_price_equilibrium)

open PrivPrivSPA MeasureTheory ProbabilityTheory
variable {N : ℕ} {P : SymPrior N}
private instance (I : RealInfo P) : IsProbabilityMeasure I.sigLaw := by
  unfold InfoStructure.sigLaw
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
private instance (I : RealInfo P) : IsMarkovKernel (postOf I.π) := by unfold postOf; infer_instance
private lemma disintegration (I : RealInfo P) :
    I.sigLaw ⊗ₘ postOf I.π = I.π.map Prod.swap := by
  have he : (I.π.map Prod.swap).fst = I.sigLaw := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [← he,postOf,Measure.disintegrate]

private lemma posterior_bounds (I : RealInfo P) :
    ∀ᵐ s ∂I.sigLaw, ∀ᵐ v ∂postOf I.π s, ∀ i, v i ∈ Set.Icc (0:ℝ) 1 := by
  have hs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  rw [← I.fst_eq] at hs
  apply Measure.ae_ae_of_ae_compProd (p := fun z : (Fin N → ℝ) × (Fin N → ℝ) => ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1)
  rw [disintegration]
  apply (ae_map_iff measurable_swap.aemeasurable ?_).mpr
  swap
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs] with p hp i
  exact P.V_subset (P.support_subset _ hp i)

private lemma maxMeas {N : ℕ} : Measurable (@maxv N) := by
  exact Measurable.iSup fun i => measurable_pi_apply i
private lemma secMeas {N : ℕ} : Measurable (@secmax N) := by
  exact Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
private lemma allocMeas {N : ℕ} (i : Fin N) : Measurable (fun b => alloc b i) := by
  classical
  have hm (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) maxMeas
  have hn : Measurable (fun b : Fin N → ℝ => (numMax b : ℝ)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hm j) measurable_const measurable_const
  exact (hn.inv).ite (hm i) measurable_const
private lemma alloc_sum {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) :
    ∑ i, alloc b i = 1 := by
  classical
  have ht : (Finset.univ.filter (fun i => b i = maxv b)).Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := b)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hn : numMax b ≠ 0 := ht.card_pos.ne'
  simp only [alloc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (numMax b : ℝ) * _ = 1
  simp [hn]
private lemma alloc_bounds {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alloc b i ∧ alloc b i ≤ 1 := by
  have h (j) : 0 ≤ alloc b j := by unfold alloc; split <;> positivity
  exact ⟨h i, (Finset.single_le_sum (f := fun j => alloc b j) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq (alloc_sum b)⟩
section
variable {N : ℕ} {P : SymPrior N} {S : Fin N → Type} [∀ i, MeasurableSpace (S i)]
private lemma bid_meas (σ : (i : Fin N) → MixedStrategy (S i)) : Measurable (bidLaw σ) := by
  have (s : (i : Fin N) → S i) : IsProbabilityMeasure (bidLaw σ s) := by
    unfold bidLaw
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [bidLaw, Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => ((σ i).κ.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

end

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

private lemma deviation_bound {N : ℕ} (hN : 2 ≤ N) (s d : Fin N → ℝ) (i : Fin N)
    (hother : ∀ j ≠ i, d j = s j) (x : ℝ) (hx : x ≤ secmax s) :
    alloc d i * (x - secmax d) ≤ 0 := by
  classical
  by_cases hi : d i = maxv d
  · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨k,hk⟩ := exists_ne i
    let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
    have hs : secmax s ≤ s j := by
      rw [hj]
      exact ciInf_le (Finite.bddBelow_range (fun t : Fin N => ⨆ j : {j : Fin N // j ≠ t}, s j)) i
    have hd : d j ≤ d i := hi ▸ le_ciSup (Finite.bddAbove_range d) (j : Fin N)
    have H := min_pair_le_secmax d (j : Fin N) i j.2
    rw [min_eq_left hd,hother _ j.2] at H
    exact mul_nonpos_of_nonneg_of_nonpos (by simp [alloc,hi]) (sub_nonpos.mpr (hx.trans (hs.trans H)))
  · simp [alloc,hi]

private lemma integrate_post_bids (I : RealInfo P) (σ : (i : Fin N) → MixedStrategy ℝ)
    (f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ s v, (∀ i, v i ∈ Set.Icc 0 1) → ∀ᵐ d ∂bidLaw σ s, ‖f (v,d)‖ ≤ C) :
    (∫ p, ∫ d, f (p.1,d) ∂bidLaw σ p.2 ∂I.π) =
    ∫ s, ∫ d, ∫ v, f (v,d) ∂postOf I.π s ∂bidLaw σ s ∂I.sigLaw := by
  let K : Kernel ((Fin N → ℝ) × (Fin N → ℝ)) (Fin N → ℝ) :=
    ⟨fun z => bidLaw σ z.1, (bid_meas σ).comp measurable_fst⟩
  let : IsMarkovKernel K := ⟨fun z => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩
  let F (z : (Fin N → ℝ) × (Fin N → ℝ)) := ∫ d, f (z.2,d) ∂K z
  have hF : StronglyMeasurable F := StronglyMeasurable.integral_kernel_prod_right' (κ := K)
    ((hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable)
  have hmu : ∀ᵐ z ∂(I.sigLaw ⊗ₘ postOf I.π), ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1 := by
    apply Measure.ae_compProd_of_ae_ae _ (posterior_bounds I)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
  have hInt : Integrable F (I.sigLaw ⊗ₘ postOf I.π) := by
    apply (integrable_const C).mono' hF.aestronglyMeasurable
    filter_upwards [hmu] with z hz
    simpa [F,Measure.real_def] using
      (norm_integral_le_of_norm_le_const (μ := K z) (hC z.1 z.2 hz))
  calc
    _ = ∫ z, F z ∂(I.π.map Prod.swap) := (integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ s, ∫ v, F (s,v) ∂postOf I.π s ∂I.sigLaw := by rw [← disintegration,Measure.integral_compProd hInt]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [posterior_bounds I] with s hs
      let : IsProbabilityMeasure (bidLaw σ s) := by unfold bidLaw; infer_instance
      apply integral_integral_swap (μ := postOf I.π s) (ν := bidLaw σ s) (f := fun v d => f (v,d))
      apply (integrable_const C).mono' hf.aestronglyMeasurable
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm measurable_const)).mpr
      filter_upwards [hs] with v hv using hC s v hv

private lemma payoff_post (hN : 2 ≤ N) (I : RealInfo P) (σ : Fin N → MixedStrategy ℝ)
    (hσ : ∀ i, InBidSpace P.vbar (σ i)) (i : Fin N) :
    I.bidderSurplus σ i = ∫ s, ∫ d, alloc d i * (interim (postOf I.π) s i - secmax d)
      ∂bidLaw σ s ∂I.sigLaw := by
  let : Nonempty (Fin N) := ⟨i⟩
  let f (z : (Fin N → ℝ) × (Fin N → ℝ)) := alloc z.2 i * (z.1 i - secmax z.2)
  have hf : Measurable f := ((allocMeas i).comp measurable_snd).mul
    (((measurable_pi_apply i).comp measurable_fst).sub (secMeas.comp measurable_snd))
  trans ∫ s, ∫ d, ∫ v, f (v,d) ∂postOf I.π s ∂bidLaw σ s ∂I.sigLaw
  · apply integrate_post_bids I σ f hf 1
    intro s v hv
    have hall (j : Fin N) : ∀ᵐ d ∂bidLaw σ s, d j ∈ Set.Icc 0 P.vbar :=
      Measure.tendsto_eval_ae_ae (μ := fun k => (σ k).κ (s k)) (i := j) (ae_iff.mpr (hσ j (s j)))
    filter_upwards [ae_all_iff.mpr hall] with d hd
    obtain ⟨k,hk⟩ := exists_eq_ciInf_of_finite (f := fun k : Fin N => ⨆ j : {j : Fin N // j ≠ k}, d j)
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨l,hl⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨l,hl⟩⟩
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ k} => d j)
    have he : secmax d = d j := (hj.trans hk).symm
    change |alloc d i * (v i - secmax d)| ≤ 1
    rw [abs_mul, abs_of_nonneg (alloc_bounds _ _).1,he]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(hv i).1,(hd j).2,(P.V_subset P.vbar_isGreatest.1).2],
      by linarith [(hv i).2,(hd j).1]⟩
  · apply integral_congr_ae
    filter_upwards [posterior_bounds I] with s hs
    apply integral_congr_ae
    filter_upwards with d
    have hi : Integrable (fun v : Fin N → ℝ => v i) (postOf I.π s) := by
      apply (integrable_const (1:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable
      filter_upwards [hs] with v hv using (Real.norm_of_nonneg (hv i).1).trans_le (hv i).2
    simp [f,integral_const_mul,integral_sub hi (integrable_const _),interim]

private lemma unique_eq {s : Fin N → ℝ} {k : Fin N} (hu : IsUniqueTop s k) :
    s k = maxv s ∧ ∀ i, s i = maxv s → i = k := by
  let : Nonempty (Fin N) := ⟨k⟩
  have hk : s k = maxv s := le_antisymm (le_ciSup (Finite.bddAbove_range s) k)
    (ciSup_le fun j => by
      by_cases h : j = k
      · simp [h]
      · exact (hu j h).le)
  refine ⟨hk, fun i hi => ?_⟩
  by_contra h
  exact (hu i h).ne (hi.trans hk.symm)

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

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N)
    (hcommon : ∀ v ∈ P.pmf.support, ∀ i j, v i = v j)
    (R : ℝ) (hR : 0 ≤ R) (hRM : R ≤ P.welMax) :
    ∃ I : RealInfo P, I.IsPrivatePrivate ∧ I.IsBNE (truthful N P.vbar) ∧ I.IsEfficient (truthful N P.vbar) ∧
      I.revenue (truthful N P.vbar) = R ∧ I.surplus (truthful N P.vbar) = P.welMax-R := by
  classical
  let k : Fin N := ⟨0,by omega⟩
  let : Nonempty (Fin N) := ⟨k⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  let : IsProbabilityMeasure P.law := by dsimp [SymPrior.law]; infer_instance
  have hS : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  have hbv (i : Fin N) : ∀ᵐ v ∂P.law, v i ∈ Set.Icc 0 P.vbar := hS.mono fun v hv =>
    ⟨(P.V_subset (P.support_subset _ hv i)).1,P.vbar_isGreatest.2 (P.support_subset _ hv i)⟩
  have hi (i : Fin N) : Integrable (fun v : Fin N → ℝ => v i) P.law := (integrable_const P.vbar).mono'
    (measurable_pi_apply i).aestronglyMeasurable ((hbv i).mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  let m := P.welMax
  have hvmax (i) : ∀ᵐ v ∂P.law, v i = maxv v := by
    filter_upwards [hS] with v hv
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := v)
    exact (hcommon v hv i j).trans hj
  have hmean (i) : ∫ v, v i ∂P.law = m := integral_congr_ae (hvmax i)
  have hmb : m ≤ P.vbar := by simpa [hmean] using integral_mono_ae (hi k) (integrable_const P.vbar) ((hbv k).mono fun _ h => h.2)
  let s (j : Fin N) := if j=k then m else R
  have hsb (j) : s j ∈ Set.Icc 0 P.vbar := by dsimp [s]; split <;> exact ⟨by linarith,by linarith⟩
  let μ := Measure.dirac s
  let K := Kernel.const (Fin N → ℝ) P.law
  let π := (μ ⊗ₘ K).map Prod.swap
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have : IsMarkovKernel K := by dsimp [K]; infer_instance
  have hp : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  let I : RealInfo P := ⟨π,hp,by change (Measure.map Prod.swap _).fst = _
                                 rw [Measure.fst_map_swap,Measure.snd_compProd]; simp [K]⟩
  have hsig : I.sigLaw = μ := Measure.snd_map_swap.trans (Measure.fst_compProd μ K)
  have hpost : postOf I.π s = P.law := by
    have he : I.π.map Prod.swap = μ ⊗ₘ K := by change (Measure.map Prod.swap _).map Prod.swap = _; simp [Measure.map_map measurable_swap measurable_swap,Function.comp_def]
    have H : postOf I.π =ᵐ[μ] K := by unfold postOf; simp only [he]; exact condKernel_compProd _ _
    simpa [Filter.EventuallyEq,μ,K] using H
  have hmarg (i : Fin N) : I.sigMarg i = Measure.dirac (s i) := by
    change I.π.map (Function.eval i ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd]
    change I.sigLaw.map _ = _
    simp [hsig,μ,Measure.map_dirac' (measurable_pi_apply i)]
  have hPP : I.IsPrivatePrivate := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((measurable_pi_apply i).comp measurable_snd).aemeasurable)).mpr
    change I.sigLaw = Measure.pi (fun i => I.sigMarg i)
    have clip (j) : max 0 (min (s j) P.vbar) = s j := by rw [min_eq_left (hsb j).2,max_eq_right (hsb j).1]
    simpa only [hmarg,hsig,μ,bidLaw,truthful,Kernel.deterministic_apply,clip] using (truthful_law P.vbar s).symm
  have hadm (i : Fin N) : I.BidRestricted i (truthful N P.vbar i) := by
    have hsm : s i ≤ m := by dsimp [s]; split <;> linarith
    have H := own_tail P I i (s i) K μ (hsig ▸ Measure.AbsolutelyContinuous.rfl) (by rw [hsig])
      (Filter.Eventually.of_forall fun _ => tail_of_mean P.law i (s i) (hi i) (hsm.trans_eq (hmean i).symm))
    have hval : I.ownPosterior i (s i) (Set.Ici (s i)) ≠ 0 := by simpa [μ,Measure.map_dirac' (measurable_pi_apply i)] using H
    simp [InfoStructure.BidRestricted,hmarg,truthful,Kernel.deterministic_apply,Measure.dirac_apply,min_eq_left (hsb i).2,max_eq_right (hsb i).1,hval]
  have hsec : secmax s = R := by
    obtain ⟨l,hl⟩ := exists_ne k
    have H := min_pair_le_secmax s l k hl
    have hL : min (s l) (s k) = R := by simp [s,m,hl,min_eq_left hRM]
    rw [hL] at H
    apply le_antisymm _ H
    apply (ciInf_le (Finite.bddBelow_range (fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)) k).trans
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨l,hl⟩⟩
    exact ciSup_le fun j => by simp [s,j.2]
  have hclip : (fun j => max 0 (min (s j) P.vbar)) = s := funext fun j => by rw [min_eq_left (hsb j).2,max_eq_right (hsb j).1]
  have hsAE : ∀ᵐ p ∂I.π, p.2 = s := ae_of_ae_map measurable_snd.aemeasurable (show ∀ᵐ t ∂I.sigLaw, t=s by simp [hsig,μ])
  have hr : I.revenue (truthful N P.vbar) = R := by
    unfold InfoStructure.revenue
    calc
      _ = ∫ _ : (Fin N → ℝ) × (Fin N → ℝ), R ∂I.π := by
        apply integral_congr_ae; filter_upwards [hsAE] with p h; simp [h,truthful_law,hclip,hsec]
      _ = _ := by simp
  have he : I.IsEfficient (truthful N P.vbar) := by
    unfold InfoStructure.IsEfficient InfoStructure.welfare SymPrior.welMax
    rw [← I.fst_eq,integral_map measurable_fst.aemeasurable maxMeas.aestronglyMeasurable]
    have H : ∀ᵐ p ∂I.π, ∀ j, p.1 j = maxv p.1 := ae_of_ae_map measurable_fst.aemeasurable (I.fst_eq ▸ ae_all_iff.mpr hvmax)
    apply integral_congr_ae
    filter_upwards [H,hsAE] with p hv hs
    simp only [hs,truthful_law,hclip,integral_dirac,hv,← Finset.sum_mul,alloc_sum,one_mul]
  have hbd : ∀ᵐ t ∂I.sigLaw, ∀ j, t j ∈ Set.Icc 0 P.vbar := by simpa [hsig,μ] using hsb
  have ht (j : Fin N) : InBidSpace P.vbar (truthful N P.vbar j) := by
    intro t
    have hmem : max 0 (min t P.vbar) ∈ Set.Icc (0:ℝ) P.vbar := ⟨le_max_left _ _,max_le (P.V_subset P.vbar_isGreatest.1).1 (min_le_right _ _)⟩
    simp [truthful,Kernel.deterministic_apply,Measure.dirac_apply',hmem]
  have bne : I.IsBNE (truthful N P.vbar) := by
    rcases lt_or_eq_of_le hRM with hlt|heq
    · have hu : IsUniqueTop s k := fun j hj => by simpa [s,hj,m] using hlt
      apply (posterior_price_equilibrium hN P I (by simpa [hsig,μ] using (show ∃ i, IsUniqueTop s i from ⟨k,hu⟩)) hbd hadm ?_ ?_).1
      · rw [WinnerDominanceUniqueTop,hsig]
        simp only [μ,ae_dirac_eq,Filter.eventually_pure]
        intro j _ _
        rw [hpost]
        exact measure_eq_zero_iff_ae_notMem.mpr ((hvmax j).mono fun _ h => not_lt.mpr h.ge)
      · simp only [hsig,μ,ae_dirac_eq,Filter.eventually_pure,interim,hpost,hmean,hsec]
        intro j hj
        have hjk : j=k := (unique_eq hu).2 j (unique_eq hj).1
        exact ⟨hRM,fun _ _ => by simp [s,hjk]⟩
    · refine ⟨fun i => ⟨ht i,hadm i⟩,?_⟩
      intro i τ hτ
      let δ := Function.update (truthful N P.vbar) i τ
      have hδ (j : Fin N) : InBidSpace P.vbar (δ j) := by
        by_cases hj : j=i
        · subst j; simpa [δ] using hτ.1
        · simpa [δ,hj] using ht j
      rw [payoff_post hN I δ hδ,payoff_post hN I _ ht,hsig]
      simp only [μ,integral_dirac,interim,hpost,hmean,truthful_law,hclip,hsec,heq,← show m=P.welMax from rfl,sub_self,mul_zero]
      apply integral_nonpos_of_ae
      have H (j : Fin N) : ∀ᵐ d ∂bidLaw δ s, j ≠ i → d j = s j := by
        by_cases hj : j=i
        · simp [hj]
        · have H : ∀ᵐ d ∂bidLaw δ s, d j = s j := by
            apply Measure.tendsto_eval_ae_ae (μ := fun j => (δ j).κ (s j)) (i := j) (U := {x | x = s j})
            simp [δ,hj,truthful,Kernel.deterministic_apply,min_eq_left (hsb j).2,max_eq_right (hsb j).1]
          exact H.mono fun _ h _ => h
      filter_upwards [ae_all_iff.mpr H] with d hd using deviation_bound hN s d i hd m (by rw [hsec,heq])
  have acc := surplus_add_revenue hN P _ I _ ht
  rw [hr,show I.welfare _ = P.welMax from he] at acc
  exact ⟨I,hPP,bne,he,hr,by linarith⟩
