-- Prove2me | solution 1 for PrivPrivSPA.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:29:17.556807+00:00
-- url     : https://prove2.me/submissions/8c7ccd1c-a918-49cc-945c-67a450b28d6b

import Theorems.hex_7f.hex_03.Thm_PrivPrivSPA_average_phiWin
import Theorems.hex_6d.hex_65.Thm_PrivPrivSPA_average_tieWeightedLaw
open MeasureTheory ProbabilityTheory PrivPrivSPA
open MeasureTheory.Measure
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

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ P.vbar) (ρ : Fin N → Measure ((Fin N → ℝ) × (Fin N → ℝ)))
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hsupp : ∀ i, ρ i (winSet i ×ˢ sbar a b i)ᶜ = 0)
    (h1 : ∀ i, (ρ i).map Prod.fst = tieWeightedLaw P i)
    (h2 : ∀ i, (ρ i).map Prod.snd = phiWin a b i)
    (h3 : ∀ i, ∀ᵐ s ∂(phiWin a b i), interim (postOf (ρ i)) s i = secmax s) :
    ∃ I : RealInfo P, I.π = (N : ENNReal)⁻¹ • ∑ i, ρ i ∧
      I.IsPrivatePrivate ∧ (∀ i, I.sigMarg i = uniformIoo a b) ∧
      (∀ᵐ s ∂I.sigLaw, ∀ i, s ∈ shat a b i →
        ∀ j, WDAt (postOf I.π s) s j ∧ NRWAt (postOf I.π s) s j) ∧
      ((∀ (ξ : Equiv.Perm (Fin N)) (i : Fin N),
          (ρ i).map (fun p => (p.1 ∘ ξ, p.2 ∘ ξ)) = ρ (ξ⁻¹ i)) → IsSymPP I.π a b) := by
  classical
  let c := (N : ℝ≥0∞)⁻¹
  have hn : (N:ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  let π := c • ∑ i, ρ i
  have hπ : IsProbabilityMeasure π := by
    constructor
    simp [π,c,Measure.finsetSum_apply,Measure.smul_apply,ENNReal.inv_mul_cancel hn (by simp)]
  have hmap {X : Type} [MeasurableSpace X] {f : (Fin N → ℝ) × (Fin N → ℝ) → X} (hf : Measurable f) :
      π.map f = c • ∑ i, (ρ i).map f := by dsimp only [π]; rw [Measure.map_smul,Measure.map_finset_sum hf.aemeasurable]
  let I : RealInfo P := ⟨π,hπ,by rw [hmap measurable_fst]; simpa only [h1] using average_tieWeightedLaw hN P⟩
  let ν := uniformIoo a b
  let μ := Measure.pi (fun _ : Fin N => ν)
  have : IsProbabilityMeasure ν := uniform_prob hab
  have : NullSingletonClass ν := ⟨fun x => by simp [ν,uniformIoo,Measure.smul_apply]⟩
  have hmix : I.sigLaw = c • ∑ i : Fin N, phiWin a b i := by
    change π.map Prod.snd = _
    rw [hmap measurable_snd]
    simp only [h2]
  have hμ : I.sigLaw = μ := hmix.trans (average_phiWin hN a b hab)
  have hmarg (i : Fin N) : I.sigMarg i = ν := by
    change π.map (Function.eval i ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd]
    change I.sigLaw.map _ = _
    rw [hμ,(measurePreserving_eval _ i).map_eq]
  have hPP : I.IsPrivatePrivate := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((measurable_pi_apply i).comp measurable_snd).aemeasurable)).mpr
    change I.sigLaw = Measure.pi (fun i => I.sigMarg i)
    simpa only [hmarg] using hμ
  refine ⟨I,rfl,hPP,hmarg,?_,?_⟩
  · have hmS (i : Fin N) : MeasurableSet (shat a b i) := by
      unfold shat IsUniqueTop
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
    have distinct : ∀ᵐ s ∂I.sigLaw, Function.Injective s := hμ ▸ iid_distinct ν
    rw [hmix,ae_ennreal_smul_measure_iff hc,ae_finsetSum_measure_iff] at distinct
    have cell (i : Fin N) : ∀ᵐ s ∂phiWin a b i, s ∈ shat a b i := by
      have ha : ∀ᵐ s ∂phiWin a b i, s ∈ sbar a b i := by
        apply ae_smul_measure
        exact ae_restrict_mem (msbar a b i)
      filter_upwards [ha,distinct i (Finset.mem_univ _)] with s hs hd
      exact ⟨hs.1,fun j hj => lt_of_le_of_ne ((le_ciSup (Finite.bddAbove_range s) j).trans_eq hs.2.symm) (hd.ne hj)⟩
    have mk (i : Fin N) : IsMarkovKernel (postOf (ρ i)) := by unfold postOf; infer_instance
    let K := ∑ i, Kernel.piecewise (hmS i) (postOf (ρ i)) 0
    have hKF (t : Finset (Fin N)) : IsFiniteKernel (∑ i ∈ t, Kernel.piecewise (hmS i) (postOf (ρ i)) 0) := by
      induction t using Finset.induction_on with
      | empty => simp; infer_instance
      | insert k t hk ih =>
        rw [Finset.sum_insert hk]
        infer_instance
    have : IsFiniteKernel K := hKF _
    have hK (i : Fin N) {s} (hs : s ∈ shat a b i) : K s = postOf (ρ i) s := by
      dsimp only [K]
      rw [Kernel.finsetSum_apply,Finset.sum_eq_single i]
      · simp [Kernel.piecewise_apply,hs]
      · intro j _ hj
        have hj' : s ∉ shat a b j := fun h => (hs.2 j hj).not_gt (h.2 i hj.symm)
        simp [Kernel.piecewise_apply,hj']
      · simp
    have hfst (i : Fin N) : ((ρ i).map Prod.swap).fst = phiWin a b i := by
      rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
      exact h2 i
    have hiK (i : Fin N) : phiWin a b i ⊗ₘ K = (ρ i).map Prod.swap := by
      have H := Measure.compProd_congr (μ := phiWin a b i) (κ := K) (η := postOf (ρ i))
        ((cell i).mono fun s hs => hK i hs)
      rw [H,← hfst,postOf,Measure.disintegrate]
    have hfstI : (π.map Prod.swap).fst = I.sigLaw := by
      rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
      rfl
    have hfin (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := h2 i ▸
      Measure.isProbabilityMeasure_map (μ := ρ i) measurable_snd.aemeasurable
    have hKI : I.sigLaw ⊗ₘ K = π.map Prod.swap := by
      rw [hmix, ← Measure.sum_fintype, Measure.compProd_smul_left, Measure.compProd_sum_left,
        Measure.sum_fintype,hmap measurable_swap]
      simp only [hiK]
    have hpost := eq_condKernel_of_measure_eq_compProd (ρ := π.map Prod.swap) K
      (by rw [hfstI,hKI])
    rw [hfstI] at hpost
    change ∀ᵐ s ∂I.sigLaw, K s = postOf I.π s at hpost
    have hloc (i : Fin N) : ∀ᵐ s ∂phiWin a b i, ∀ᵐ v ∂postOf (ρ i) s, v i = maxv v := by
      apply Measure.ae_ae_of_ae_compProd (p := fun z : (Fin N → ℝ) × (Fin N → ℝ) => z.2 i = maxv z.2)
      rw [← hfst,postOf,Measure.disintegrate]
      apply (ae_map_iff measurable_swap.aemeasurable (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
        ((Measurable.iSup (fun j : Fin N => measurable_pi_apply (X := fun _ : Fin N => ℝ) j)).comp measurable_snd))).mpr
      filter_upwards [show ∀ᵐ p ∂ρ i, p ∈ winSet i ×ˢ sbar a b i from ae_iff.mpr (hsupp i)] with p hp using hp.1
    have hh : ∀ᵐ s ∂I.sigLaw, ∀ i, s ∈ shat a b i →
        ∀ j, WDAt (K s) s j ∧ NRWAt (K s) s j := by
      rw [hmix,ae_ennreal_smul_measure_iff hc,ae_finsetSum_measure_iff]
      intro k _
      filter_upwards [cell k,hloc k,h3 k] with s hk hv hmean
      intro i hi j
      rw [hK k hk]
      constructor
      · intro hj
        have he : j = k := by
          by_contra h
          exact (hk.2 j h).not_ge (hj.ge.trans' (le_ciSup (Finite.bddAbove_range s) k))
        subst j
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hv] with v h using not_lt.mpr h.ge
      · intro hj
        have he : j = k := by
          by_contra h
          exact (hk.2 j h).not_ge (hj.ge.trans' (le_ciSup (Finite.bddAbove_range s) k))
        subst j
        exact hmean
    filter_upwards [hpost,hh] with s hs h using hs ▸ h
  · intro heq
    refine ⟨hab,hPP,hmarg,?_⟩
    intro e
    change π.map _ = π
    have hf : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => (p.1 ∘ e,p.2 ∘ e)) :=
      (measurable_pi_lambda _ fun j => (measurable_pi_apply (e j)).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun j => (measurable_pi_apply (e j)).comp measurable_snd)
    rw [hmap hf]
    simp only [heq,π]
    exact congrArg (c • ·) (Equiv.sum_comp e.symm ρ)
