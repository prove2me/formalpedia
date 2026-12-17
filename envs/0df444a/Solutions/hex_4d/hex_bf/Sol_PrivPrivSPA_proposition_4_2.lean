-- Prove2me | solution 1 for PrivPrivSPA.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:23:14.808224+00:00
-- url     : https://prove2.me/submissions/817c4a3e-a8b9-483c-a5e7-74a8ba256672

import Theorems.hex_50.hex_03.Thm_PrivPrivSPA_theorem_5_1
import Theorems.hex_a0.hex_95.Thm_PrivPrivSPA_common_value_split
import Theorems.hex_2b.hex_f3.Thm_PrivPrivSPA_frontier_value_decomposition
import Theorems.hex_62.hex_4d.Thm_PrivPrivSPA_positive_gap_atom
import Theorems.hex_5d.hex_9c.Thm_PrivPrivSPA_small_price_single_large_tail
import Theorems.hex_c4.hex_6b.Thm_PrivPrivSPA_equilibrium_low_price_atom_bound
import Theorems.hex_e1.hex_84.Thm_PrivPrivSPA_surplus_add_revenue
import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game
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

private lemma mixed_indep (I : InfoStructure P S) (σ : (i : Fin N) → MixedStrategy (S i))
    (hind : I.IsPrivatePrivate) :
    iIndepFun (fun i (z : ((Fin N → ℝ) × ((i : Fin N) → S i)) × (Fin N → ℝ)) => z.2 i)
      (I.π ⊗ₘ mixedKernel I σ) := by
  classical
  let μ := I.π ⊗ₘ mixedKernel I σ
  have hm (i : Fin N) : Measurable (fun z : ((Fin N → ℝ) × ((i : Fin N) → S i)) × (Fin N → ℝ) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  symm
  apply Measure.pi_eq
  intro t ht
  rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi ht),
    Measure.compProd_apply (measurable_snd (MeasurableSet.univ_pi ht))]
  change (∫⁻ p, (Measure.pi (fun i => (σ i).κ (p.2 i))) (Set.univ.pi t) ∂I.π) = _
  simp_rw [Measure.pi_pi]
  have hfun (i : Fin N) : Measurable (fun p : (Fin N → ℝ) × ((j : Fin N) → S j) => (σ i).κ (p.2 i) (t i)) :=
    ((σ i).κ.measurable_coe (ht i)).comp ((measurable_pi_apply i).comp measurable_snd)
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (hind.comp
    (fun i s => (σ i).κ s (t i)) (fun i => (σ i).κ.measurable_coe (ht i))) hfun).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.map_apply (hm i) (ht i),Measure.compProd_apply ((hm i) (ht i))]
  apply lintegral_congr
  intro p
  exact ((measurePreserving_eval (fun j => (σ j).κ (p.2 j)) i).measure_preimage (ht i).nullMeasurableSet).symm

end
variable {N : ℕ}
private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) :
    (∀ ε : ℝ, 0 < ε →
      ∃ (S : Fin N → Type) (_ : ∀ i, MeasurableSpace (S i)) (I : InfoStructure P S)
      (σ : (i : Fin N) → MixedStrategy (S i)),
        I.IsPrivatePrivate ∧ I.IsBNE σ ∧ I.IsEfficient σ ∧ P.welMax - ε ≤ I.surplus σ) ↔
      P.CommonOrSinglePositive := by
  classical
  let k0 : Fin N := ⟨0,by omega⟩
  let : Nonempty (Fin N) := ⟨k0⟩
  constructor
  swap
  · intro hp ε hε
    by_cases hc : ∀ v ∈ P.pmf.support, ∀ i j, v i = v j
    · have hm : 0 ≤ P.welMax := by
        have H : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
          ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
        exact integral_nonneg_of_ae (H.mono fun v h => ((P.V_subset (P.support_subset _ h k0)).1.trans (le_ciSup (Finite.bddAbove_range v) k0)))
      obtain ⟨I,hPP,hσ,he,_,hs⟩ := common_value_split hN P hc 0 le_rfl hm
      exact ⟨_,_,I,_,hPP,hσ,he,by linarith⟩
    obtain ⟨q,c,d,C,D,_,_,hq,hq1,hc0,_,hd,_,hm,_⟩ := frontier_value_decomposition hN P hp hc
    have hmpos : 0 < P.welMax := hm ▸ add_pos_of_nonneg_of_pos (mul_nonneg hq hc0) (mul_pos (sub_pos.mpr hq1) hd)
    let R := min (ε/2) (P.welMax/2)
    have hr : 0 < R := lt_min (by linarith) (by linarith)
    have hRε : R ≤ ε/2 := min_le_left _ _
    have hRm : R ≤ P.welMax/2 := min_le_right _ _
    obtain ⟨S,ms,I,σ,hI,hσ,he,_,hbs⟩ := theorem_5_1 hN P hp R hr (P.welMax-R) R (by linarith) hr.le (by ring) le_rfl (Or.inl (by linarith))
    exact ⟨S,ms,I,σ,hI,hσ,he,by linarith⟩
  intro H
  by_contra hbad
  obtain ⟨hvbar,m,L,hm,hL,hw⟩ := positive_gap_atom hN P hbad
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let t := min (P.vbar/2) (L*m/(4*N))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htb : t ≤ P.vbar := (min_le_left _ _).trans (by linarith)
  have hNt : N*t ≤ L*m/4 := by
    have htt : t ≤ L*m/(4*N) := min_le_right _ _
    have Ht := (le_div_iff₀ (by positivity : (0:ℝ) < 4*N)).mp htt
    linarith only [Ht]
  let γ := m/(2*N)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hNγ : (N:ℝ)*γ=m/2 := by dsimp [γ]; field_simp
  let ε := t*γ^2/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨S,ms,I,σ,hI,hσ,he,hbs⟩ := H ε hε
  have hacc := surplus_add_revenue hN P S I σ (fun j => (hσ.1 j).1)
  rw [show I.welfare σ = P.welMax from he] at hacc
  have hrev : I.revenue σ < t*γ^2 := by
    have H' : ε < t*γ^2 := by dsimp [ε]; linarith [mul_pos ht (sq_pos_of_pos hγ)]
    linarith
  let Ω := ((Fin N → ℝ) × ((i : Fin N) → S i)) × (Fin N → ℝ)
  let K := mixedKernel I σ
  let J := I.π ⊗ₘ K
  let V (z : Ω) := z.1.1
  let b (z : Ω) := z.2
  have hV : Measurable V := measurable_fst.comp measurable_fst
  have hbM : Measurable b := measurable_snd
  have hmap : J.map V = P.law := by
    change J.map (Prod.fst ∘ Prod.fst) = P.law
    rw [← Measure.map_map measurable_fst measurable_fst]
    change J.fst.map Prod.fst = _
    rw [Measure.fst_compProd]; exact I.fst_eq
  have hvs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  have hv : ∀ᵐ z ∂J, ∀ i, V z i ∈ Set.Icc (0:ℝ) 1 :=
    (ae_of_ae_map hV.aemeasurable (hmap ▸ hvs)).mono fun z hz i => P.V_subset (P.support_subset _ hz i)
  have hb : ∀ᵐ z ∂J, ∀ i, b z i ∈ Set.Icc (0:ℝ) 1 := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc
    filter_upwards with p
    apply ae_all_iff.mpr
    intro i
    apply Measure.tendsto_eval_ae_ae (μ := fun j => (σ j).κ (p.2 j)) (i := i)
    exact (ae_iff.mpr ((hσ.1 i).1 (p.2 i))).mono fun _ h => ⟨h.1,h.2.trans (P.V_subset P.vbar_isGreatest.1).2⟩
  have priceB : ∀ᵐ z ∂J, secmax (b z) ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hb] with z hz
    obtain ⟨j,hj⟩ := price_member hN (b z)
    rw [← hj]; exact hz j
  have hpi : Integrable (fun z => secmax (b z)) J := (integrable_const (1:ℝ)).mono' (secMeas.comp hbM).aestronglyMeasurable
    (priceB.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hprice : ∫ z, secmax (b z) ∂J = I.revenue σ := by rw [Measure.integral_compProd hpi]; rfl
  obtain ⟨k,hk⟩ := small_price_single_large_tail J b hbM (mixed_indep I σ hI) (priceB.mono fun _ h => h.1) hpi t γ ht hγ (hprice.trans_lt hrev)
  obtain ⟨w,hwM,hwL,hwk⟩ := hw k
  let M (z : Ω) := maxv (V z)
  let F (z : Ω) := ∑ i, alloc (b z) i * V z i
  have maxbd : ∀ᵐ z ∂J, M z ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hv] with z hz
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := V z)
    change V z j = M z at hj
    exact hj ▸ hz j
  have hle (z) : F z ≤ M z := by
    calc
      _ ≤ ∑ i, alloc (b z) i*M z := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range (V z)) i) (alloc_bounds _ _).1
      _ = _ := by rw [← Finset.sum_mul,alloc_sum,one_mul]
  have hmi : Integrable M J := (integrable_const (1:ℝ)).mono' (maxMeas.comp hV).aestronglyMeasurable
    (maxbd.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hfi : Integrable F J := by
    apply (integrable_const (1:ℝ)).mono' (Finset.measurable_sum _ fun i _ =>
      ((allocMeas i).comp hbM).mul ((measurable_pi_apply i).comp hV)).aestronglyMeasurable
    filter_upwards [hv,maxbd] with z h hm'
    have h0 : 0 ≤ F z := Finset.sum_nonneg fun i _ => mul_nonneg (alloc_bounds _ _).1 (h i).1
    exact (Real.norm_of_nonneg h0).trans_le ((hle z).trans hm'.2)
  have hmEq : ∫ z, M z ∂J = P.welMax := by rw [SymPrior.welMax,← hmap,integral_map hV.aemeasurable maxMeas.aestronglyMeasurable]
  have hfEq : ∫ z, F z ∂J = I.welfare σ := by rw [Measure.integral_compProd hfi]; rfl
  have heq := (integral_eq_iff_of_ae_le hfi hmi (Filter.Eventually.of_forall hle)).mp (hfEq.trans (he.trans hmEq.symm))
  have htop : ∀ᵐ z ∂J, b z k = maxv (b z) → V z k = M z := by
    filter_upwards [heq] with z hz htop
    by_contra hn
    have hlt := lt_of_le_of_ne (le_ciSup (Finite.bddAbove_range (V z)) k) hn
    have hnum : 0 < numMax (b z) := Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,htop⟩⟩
    have hpos : 0 < alloc (b z) k := by simp [alloc,htop,hnum]
    have eq : ∑ i, alloc (b z) i*(M z-V z i) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,alloc_sum,one_mul]
      exact sub_eq_zero.mpr hz.symm
    have Hk := Finset.single_le_sum (s := Finset.univ) (f := fun i => alloc (b z) i*(M z-V z i))
      (fun i _ => mul_nonneg (alloc_bounds _ _).1 (sub_nonneg.mpr (le_ciSup (Finite.bddAbove_range (V z)) i))) (Finset.mem_univ k)
    rw [eq] at Hk
    exact (not_lt_of_ge Hk) (mul_pos hpos (sub_pos.mpr hlt))
  let E := {z : Ω | V z=w ∧ maxv (b z)<t}
  let B (j : Fin N) := if j=k then (∅ : Set Ω) else {z | t ≤ b z j}
  have hcov : ∀ᵐ z ∂J, V z = w → z ∈ (E ∪ ⋃ j, B j) := by
    filter_upwards [htop] with z hz hzw
    change V z=w at hzw
    by_cases hhigh : ∃ j ≠ k, t ≤ b z j
    · obtain ⟨j,hj,ht⟩ := hhigh
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,by simpa [B,hj] using ht⟩)
    · apply Or.inl
      refine ⟨hzw,?_⟩
      by_contra! hbig
      obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := b z)
      have hjk : j=k := by_contra fun h => hhigh ⟨j,h,hj ▸ hbig⟩
      subst j
      have Hk := hz hj
      change V z k = maxv (V z) at Hk
      rw [hzw] at Hk
      exact hwk.ne Hk
  have hmass : J.real {z : Ω | V z=w} = m := by
    rw [← hwM,← hmap]; simp only [Measure.real,Measure.map_apply hV (measurableSet_singleton w)]; rfl
  have hB (j) : J.real (B j) ≤ γ := by
    by_cases h : j=k
    · simp [B,h,hγ.le]
    · exact (show B j = _ from if_neg h) ▸ (hk j h).le
  have hsumB : J.real (⋃ j, B j) ≤ m/2 := (measureReal_iUnion_fintype_le B).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun j _ => hB j)).trans_eq (by simpa using hNγ))
  have hcover := ENNReal.toReal_mono (measure_ne_top J _) (measure_mono_ae hcov)
  change J.real {z : Ω | V z=w} ≤ J.real (E ∪ ⋃ j, B j) at hcover
  rw [hmass] at hcover
  have hE : m/2 ≤ J.real E := by linarith [measureReal_union_le (μ := J) E (⋃ j, B j)]
  have hfloor := equilibrium_low_price_atom_bound hN P S I σ hσ K (fun _ => rfl) t ⟨ht.le,htb⟩ w
  change J.real E * ((∑ i, w i)-maxv w) ≤ N*t at hfloor
  rw [hwL] at hfloor
  have hfinal := ((mul_le_mul_of_nonneg_right hE hL.le).trans hfloor).trans hNt
  nlinarith only [hfinal,mul_pos hL hm]
