-- Prove2me | solution 1 for OODLearnable.impossibility_separate_space
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:56:08.863437+00:00
-- url     : https://prove2.me/submissions/ac6bd39a-3f29-43d1-8b2d-584ea4e18aa4

import Mathlib
import Definitions.hex_9e.hex_22.Def_OODLearnable_Basic

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OODLearnable

theorem _root_.solution {dim : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin dim))} {K : ℕ}
    (ℓ : Fin (K + 1) → Fin (K + 1) → ℝ≥0) (hℓ : IsOODLoss ℓ)
    (H : Set (𝒳 → Fin (K + 1))) (hHmeas : ∀ h ∈ H, Measurable h) (hA1 : SeparateForOOD H)
    (hVC : vcDim (phiComp H) < ⊤)
    (hsup : (⨆ h ∈ H, {x | h x ≠ Fin.last K}.encard) = ⊤) :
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
  have linear : LinearCondition ℓ 𝒟 H := by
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
        (mul_le_mul_right (iInf₂_le g hg) b) (mul_le_mul_right (iInf₂_le g hg) c)
  have neg (D : Domain 𝒳 K) (hD : D ∈ 𝒟) (hfin : IsFiniteDiscrete D) (hout : 0 < ⨅ h ∈ H, riskOut ℓ D h) : ¬ IsLearnable ℓ 𝒟 H := by
    intro hL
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
  have realize (P : Finset (𝒳 × Fin K)) (Q : Finset 𝒳)
      (hP : P.Nonempty) (hQ : Q.Nonempty)
      (sep : ∀ z ∈ P, z.1 ∉ Q) (g : 𝒳 → Fin (K+1)) (hg : g ∈ H)
      (perfect : ∀ z ∈ P, g z.1 = z.2.castSucc) :
      ∃ h ∈ H, (∀ z ∈ P, h z.1 = z.2.castSucc) ∧ ∀ x ∈ Q, h x = Fin.last K := by
    let U := ProbabilityTheory.uniformOn (P : Set (𝒳 × Fin K))
    let V := ProbabilityTheory.uniformOn (Q : Set 𝒳)
    let D : Domain 𝒳 K := ⟨⟨U,ProbabilityTheory.isProbabilityMeasure_uniformOn P.finite_toSet hP⟩,
      ⟨V,ProbabilityTheory.isProbabilityMeasure_uniformOn Q.finite_toSet hQ⟩,⟨0,by norm_num⟩⟩
    have au : ∀ᵐ z ∂U, z ∈ P := by
      rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff P.finite_toSet]
      ext z
      simp
    have av : ∀ᵐ x ∂V, x ∈ Q := by
      rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff Q.finite_toSet]
      ext x
      simp
    have hD : D ∈ separateSpace := by
      let B := P.image Prod.fst
      have sm : (marginalIn D).support ⊆ (B : Set 𝒳) := by
        apply Measure.support_subset_of_isClosed B.finite_toSet.isClosed
        change ∀ᵐ x ∂U.map Prod.fst, x ∈ B
        apply (ae_map_iff (p := fun x => x ∈ B) measurable_fst.aemeasurable B.measurableSet).mpr
        exact au.mono fun z hz => Finset.mem_image_of_mem _ hz
      exact (show Disjoint (B : Set 𝒳) (Q : Set 𝒳) from Set.disjoint_left.mpr (by
        rintro x hx hq
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact sep z hz hq)).mono sm (Measure.support_subset_of_isClosed Q.finite_toSet.isClosed av)
    have hfin : IsFiniteDiscrete D := ⟨⟨P,au⟩,⟨Q,av⟩⟩
    have iz : (⨅ h ∈ H, riskIn ℓ D h) = 0 := by
      apply le_antisymm ((iInf₂_le g hg).trans ?_) bot_le
      apply le_of_eq
      unfold riskIn
      apply (lintegral_congr_ae (au.mono fun z hz => show (ℓ (g z.1) z.2.castSucc : ℝ≥0∞) = 0 by simp [perfect z hz,(hℓ _ _).2 rfl])).trans
      simp
    have oz : (⨅ h ∈ H, riskOut ℓ D h) = 0 := by
      apply le_antisymm (le_of_not_gt fun hp => neg D hD hfin hp hL) bot_le
    let c := ENNReal.ofReal (1/2:ℝ)
    have cz : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'
    have eq := linear D hD (1/2) (by constructor <;> norm_num)
    simp only [iz,oz,mul_zero,add_zero] at eq
    let T := P.image Prod.fst ∪ Q
    let R (h : 𝒳 → Fin (K+1)) (x : T) := h x
    let S := R '' H
    have lift (v : S) : ∃ h ∈ H, R h = v.val := v.property
    choose rep hrep hrepEq using lift
    have same (h j : 𝒳 → Fin (K+1)) (he : R h = R j) : alphaRisk ℓ D (1/2) h = alphaRisk ℓ D (1/2) j := by
      have hx (x : 𝒳) (hx : x ∈ T) : h x = j x := congrFun he ⟨x,hx⟩
      unfold alphaRisk riskIn riskOut
      congr 2
      · exact lintegral_congr_ae (au.mono fun z hz => by simp only []; rw [hx z.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))])
      · exact lintegral_congr_ae (av.mono fun x hq => by simp only []; rw [hx x (Finset.mem_union_right _ hq)])
    letI : Nonempty S := ⟨⟨R g,⟨g,hg,rfl⟩⟩⟩
    obtain ⟨v,-,hmin⟩ := Finset.exists_min_image Finset.univ (fun v : S => alphaRisk ℓ D (1/2) (rep v)) Finset.univ_nonempty
    have he : alphaRisk ℓ D (1/2) (rep v) ≤ ⨅ h ∈ H, alphaRisk ℓ D (1/2) h := by
      refine le_iInf fun h => le_iInf fun hh => ?_
      let w : S := ⟨R h,⟨h,hh,rfl⟩⟩
      exact (hmin w (Finset.mem_univ _)).trans_eq (same _ _ (hrepEq w))
    rw [eq] at he
    have zero := le_antisymm he bot_le
    change ENNReal.ofReal (1-1/2:ℝ) * riskIn ℓ D (rep v) + c * riskOut ℓ D (rep v) = 0 at zero
    rw [show (1-1/2:ℝ)=1/2 by norm_num] at zero
    change c * _ + c * _ = 0 at zero
    simp [cz] at zero
    have ua : ∀ᵐ z ∂U, (ℓ (rep v z.1) z.2.castSucc : ℝ≥0∞) = 0 := by
      apply (lintegral_eq_zero_iff' ?_).mp zero.1
      exact ((measurable_of_finite (fun ij : Fin (K+1) × Fin (K+1) => (ℓ ij.1 ij.2 : ℝ≥0∞))).comp (((hHmeas _ (hrep v)).comp measurable_fst).prodMk ((measurable_of_finite Fin.castSucc).comp measurable_snd))).aemeasurable
    have va : ∀ᵐ x ∂V, (ℓ (rep v x) (Fin.last K) : ℝ≥0∞) = 0 := by
      apply (lintegral_eq_zero_iff' ?_).mp zero.2
      exact ((measurable_of_finite (fun i => (ℓ i (Fin.last K) : ℝ≥0∞))).comp (hHmeas _ (hrep v))).aemeasurable
    rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff P.finite_toSet] at ua
    rw [ae_iff,ProbabilityTheory.uniformOn_eq_zero_iff Q.finite_toSet] at va
    refine ⟨rep v,hrep v,fun z hz => (hℓ _ _).mp ?_,fun x hx => (hℓ _ _).mp ?_⟩
    · by_contra hn
      exact (Set.disjoint_iff_inter_eq_empty.mpr ua).le_bot ⟨hz,by simpa using hn⟩
    · by_contra hn
      exact (Set.disjoint_iff_inter_eq_empty.mpr va).le_bot ⟨hx,by simpa using hn⟩
  obtain ⟨k,hk⟩ := ENat.exists_nat_gt hVC.ne
  have large : (k+1 : ℕ) < (⨆ h ∈ H, {x | h x ≠ Fin.last K}.encard) := by rw [hsup]; simp
  obtain ⟨g,hg⟩ := lt_iSup_iff.mp large
  obtain ⟨mem,hcard⟩ := lt_iSup_iff.mp hg
  obtain ⟨S,hS,card⟩ := Set.exists_subset_encard_eq hcard.le
  have finite : S.Finite := Set.encard_lt_top_iff.mp (by rw [card]; simp)
  let C := finite.toFinset
  have cardC : C.card = k+1 := by
    have he : (C.card : ℕ∞) = ((k+1:ℕ) : ℕ∞) := by simpa [C,← Set.encard_coe_eq_coe_finsetCard] using card
    exact_mod_cast he
  have nong (T : Finset 𝒳) (hT : T.card = k) : ¬ VCShatters (phiComp H) T := by
    intro sh
    have he : (T.card : ℕ∞) ≤ vcDim (phiComp H) := by unfold vcDim; exact le_iSup₂ (f := fun (i : Finset 𝒳) (_ : VCShatters (phiComp H) i) => (i.card : ℕ∞)) T sh
    rw [hT] at he
    exact hk.not_ge he
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let T := C.erase z
  apply nong T (by simp [T,Finset.card_erase_of_mem hz,cardC])
  intro b
  let Q := T.filter fun x => b x = 1
  by_cases hQ : Q.Nonempty
  · let I := C.filter fun x => x ∉ Q
    have hzI : z ∈ I := by simp [I,hz,Q,T]
    have id (x : I) : ∃ y : Fin K, y.castSucc = g x := by
      apply Fin.exists_castSucc_eq.mpr
      exact hS (by simpa [C] using (Finset.mem_filter.mp x.property).1)
    choose y hy using id
    let P := I.attach.image (fun x => (x.val,y x))
    have hnP : P.Nonempty := ⟨_, Finset.mem_image_of_mem _ (I.mem_attach ⟨z,hzI⟩)⟩
    obtain ⟨h,hh,hid,hood⟩ := realize P Q hnP hQ (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp x.property).2) g mem (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      exact (hy x).symm)
    refine ⟨phi K ∘ h,⟨h,hh,rfl⟩,?_⟩
    intro x hx
    by_cases hq : x ∈ Q
    · simp [Function.comp_def,phi,hood x hq,(Finset.mem_filter.mp hq).2]
    · have bx : b x ≠ 1 := fun he => hq (Finset.mem_filter.mpr ⟨hx,he⟩)
      have xi : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx,hq⟩
      let a : I := ⟨x,xi⟩
      have e := hid _ (Finset.mem_image_of_mem (fun u : I => (u.val,y u)) (I.mem_attach a))
      change h x = (y a).castSucc at e
      have bz : b x = 0 := by omega
      simp [Function.comp_def,phi,e,bz,Fin.castSucc_ne_last]
  · refine ⟨phi K ∘ g,⟨g,mem,rfl⟩,?_⟩
    intro x hx
    have bx : b x ≠ 1 := fun he => hQ ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
    have bz : b x = 0 := by omega
    have gx : g x ≠ Fin.last K := hS (by simpa [C] using Finset.mem_of_mem_erase hx)
    simp [Function.comp_def,phi,gx,bz]

end OODLearnable
