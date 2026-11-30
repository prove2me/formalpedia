-- Prove2me | solution 1 for IdentifiableAlignment.permutation_regime_exact
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:33:56.211739+00:00
-- url     : https://prove2.me/submissions/34f60f82-a2b8-45db-abef-a2ed3269e3da

import Mathlib
import Definitions.hex_29.hex_34.Def_IdentifiableAlignment_Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

theorem _root_.solution {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb)
    (n : ℕ) (hn : 3 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (Xa : Fin n → Ω → Za) (hXm : ∀ i, Measurable (Xa i)) (hXind : iIndepFun Xa Pr)
    (hXlaw : ∀ i, Pr.map (Xa i) = latentLaw P fa)
    (σ : Equiv.Perm (Fin n)) (Xb : Fin n → Ω → Zb)
    (hσ : ∀ ξ i, Xb (σ i) ξ = alignMap fa fb (Xa i ξ)) :
    ∀ᵐ ξ ∂Pr, ∀ β ∈ Icc (0 : ℝ) 1, ∀ η : Measure (Za × Zb),
      IsOptimalCoupling (fusedCost β (empMeasure (fun i => Xa i ξ)) (empMeasure (fun j => Xb j ξ)))
          (empMeasure (fun i => Xa i ξ)) (empMeasure (fun j => Xb j ξ)) η ↔
        η = empMeasure (fun i => (Xa i ξ, Xb (σ i) ξ)) := by
  classical
  have marginal (ξ : Ω) : empMeasure (fun i => (Xa i ξ, Xb (σ i) ξ)) ∈
      couplings (empMeasure (fun i => Xa i ξ)) (empMeasure (fun j => Xb j ξ)) := by
    constructor
    · simp [empMeasure, Measure.map_smul, Measure.map_finset_sum' measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    · simp only [empMeasure, Measure.map_smul, Measure.map_finset_sum' measurable_snd.aemeasurable,
        Measure.map_dirac' measurable_snd]
      rw [Equiv.sum_comp σ (fun j => Measure.dirac (Xb j ξ))]
  letI : CompactSpace Za := fa.symm.toHomeomorph.compactSpace
  letI : CompactSpace Zb := fb.symm.toHomeomorph.compactSpace
  have H : Isometry (⇑fa) ∧ Isometry (⇑fb) := by
    constructor
    · have speed (c : unitInterval → Za) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fa ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fa.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfa (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fa (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fa.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fa.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fa ∘ ⇑δ = ⇑γ := by funext t; exact fa.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
    · have speed (c : unitInterval → Zb) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fb ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fb.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfb (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fb (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fb.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fb.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fb ∘ ⇑δ = ⇑γ := by funext t; exact fb.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
  have hia : Isometry (⇑fa.symm) := fun x y => by
    rw [← H.1.edist_eq]; simp
  have hib : Isometry (⇑fb.symm) := fun x y => by
    rw [← H.2.edist_eq]; simp
  have diagonal (ν : Measure ℝ) : w2sq ν ν = 0 := by
    let g : ℝ → ℝ × ℝ := fun x => (x,x)
    have hg : Measurable g := measurable_id.prodMk measurable_id
    have hc : ν.map g ∈ couplings ν ν := by
      constructor
      · rw [Measure.map_map measurable_fst hg]
        exact Measure.map_id
      · rw [Measure.map_map measurable_snd hg]
        exact Measure.map_id
    apply le_antisymm _ (bot_le)
    unfold w2sq
    refine (iInf₂_le (ν.map g) hc).trans ?_
    rw [lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal ((p.1-p.2)^2)) (by fun_prop) hg]
    simp [g]
  have zero_graph (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
      lddLP μ ν (inducedCoupling μ T) = 0 := by
    have hg : ∀ᵐ p ∂(inducedCoupling μ T), p.2 = T p.1 := by
      apply (ae_map_iff (measurable_id.prodMk h.2.1.continuous.measurable).aemeasurable
        (isClosed_eq continuous_snd (h.2.1.continuous.comp continuous_fst)).measurableSet).mpr
      exact Eventually.of_forall fun _ => rfl
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with p hp
    change w2sq (distLaw μ p.1) (distLaw ν p.2) = 0
    rw [hp, ← h.2.2]
    unfold distLaw
    rw [Measure.map_map (show Measurable (fun y : Zb => dist (T p.1) y) by fun_prop) h.2.1.continuous.measurable]
    simpa only [Function.comp_def, h.2.1.dist_eq] using diagonal (μ.map (dist p.1))
  have zero_gw (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
      gwCost (inducedCoupling μ T) = 0 := by
    have hg : ∀ᵐ p ∂(inducedCoupling μ T), p.2 = T p.1 := by
      apply (ae_map_iff (measurable_id.prodMk h.2.1.continuous.measurable).aemeasurable
        (isClosed_eq continuous_snd (h.2.1.continuous.comp continuous_fst)).measurableSet).mpr
      exact Eventually.of_forall fun _ => rfl
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with p hp
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with q hq
    simp [hp, hq, h.2.1.dist_eq]
  let T := alignMap fa fb
  have hT : Isometry T := hib.comp H.1
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have mapT
      (x : Fin n → Za) (f : Za → Zb) (hf : Measurable f) :
      (empMeasure x).map f = empMeasure (fun i => f (x i)) := by
    simp [empMeasure, Measure.map_smul, Measure.map_finset_sum' hf.aemeasurable, Measure.map_dirac' hf]
  have mapGraph
      (x : Fin n → Za) (f : Za → (Za × Zb)) (hf : Measurable f) :
      (empMeasure x).map f = empMeasure (fun i => f (x i)) := by
    simp [empMeasure, Measure.map_smul, Measure.map_finset_sum' hf.aemeasurable, Measure.map_dirac' hf]
  have mapDistA
      (x : Fin n → Za) (f : Za → ℝ) (hf : Measurable f) :
      (empMeasure x).map f = empMeasure (fun i => f (x i)) := by
    simp [empMeasure, Measure.map_smul, Measure.map_finset_sum' hf.aemeasurable, Measure.map_dirac' hf]
  have mapDistB
      (x : Fin n → Zb) (f : Zb → ℝ) (hf : Measurable f) :
      (empMeasure x).map f = empMeasure (fun i => f (x i)) := by
    simp [empMeasure, Measure.map_smul, Measure.map_finset_sum' hf.aemeasurable, Measure.map_dirac' hf]
  have aeReal
      (x : Fin n → ℝ) : ∀ᵐ z ∂empMeasure x, z ∈ range x := by
    exact Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr (fun i _ => by simpa using (mem_range_self i : x i ∈ range x))) _
  have aeA
      (x : Fin n → Za) : ∀ᵐ z ∂empMeasure x, z ∈ range x := by
    exact Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr (fun i _ => by simpa using (mem_range_self i : x i ∈ range x))) _
  have aeB
      (x : Fin n → Zb) : ∀ᵐ z ∂empMeasure x, z ∈ range x := by
    exact Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr (fun i _ => by simpa using (mem_range_self i : x i ∈ range x))) _
  have empPos (x : Fin n → ℝ) (i : Fin n) : 0 < empMeasure x {x i} := by
    simp only [empMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    refine ENNReal.mul_pos_iff.mpr ⟨by simp, ?_⟩
    exact (by simp : 0 < Measure.dirac (x i) {x i}).trans_le
      (Finset.single_le_sum (f := fun j => Measure.dirac (x j) {x i}) (fun _ _ => bot_le) (Finset.mem_univ i))
  have separate (u v : Fin n → ℝ) (k : Fin n) (hd : ∀ l, u k ≠ v l) :
      w2sq (empMeasure u) (empMeasure v) ≠ 0 := by
    let D (l : Fin n) := ENNReal.ofReal ((u k - v l)^2)
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
    have pos : 0 < D a * empMeasure u {u k} :=
      ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr (hd a))), empPos u k⟩
    apply ne_of_gt (pos.trans_le ?_)
    unfold w2sq
    apply le_iInf₂
    intro γ hc
    have hs : ∀ᵐ p : ℝ × ℝ ∂γ, p.2 ∈ range v := by
      apply ae_of_ae_map measurable_snd.aemeasurable
      rw [hc.2]
      exact aeReal v
    let E : Set (ℝ × ℝ) := Prod.fst ⁻¹' {u k}
    have hE : MeasurableSet E := measurable_fst (measurableSet_singleton _)
    rw [← hc.1, Measure.map_apply measurable_fst (measurableSet_singleton _),
      ← lintegral_indicator_const hE]
    apply lintegral_mono_ae
    filter_upwards [hs] with p hp
    obtain ⟨l,hl⟩ := hp
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      change p.1 = u k at h
      simpa only [h, ← hl] using ha l (Finset.mem_univ l)
    · rw [indicator_of_notMem h]
      exact bot_le
  filter_upwards [generic H.1] with ξ hgen
  let x := fun i => Xa i ξ
  let y := fun i => Xb (σ i) ξ
  let μ := empMeasure x
  let ν := empMeasure (fun j => Xb j ξ)
  let G := empMeasure (fun i => (x i, y i))
  have hy (i) : y i = T (x i) := hσ ξ i
  have hν : empMeasure y = ν := by
    unfold y ν empMeasure
    rw [Equiv.sum_comp σ (fun j => Measure.dirac (Xb j ξ))]
  have iso : IsMMIso μ ν T := by
    refine ⟨fb.symm.bijective.comp fa.bijective, hT, ?_⟩
    rw [← hν, mapT x T hT.continuous.measurable]
    congr 1
    funext i
    exact (hy i).symm
  have graph : inducedCoupling μ T = G := by
    change (empMeasure x).map (fun z => (z, T z)) = G
    rw [mapGraph x (fun z => (z, T z)) (measurable_id.prodMk hT.continuous.measurable)]
    simp only [G, hy]
  intro β hβ η
  have hz : fusedCost β μ ν G = 0 := by
    rw [← graph]
    simp [fusedCost, zero_graph _ _ _ iso, zero_gw _ _ _ iso]
  constructor
  · rintro ⟨hc,hm⟩
    change η ∈ couplings μ ν at hc
    have hzero : fusedCost β μ ν η = 0 := le_antisymm ((hm G (marginal ξ)).trans hz.le) bot_le
    have cmp (p : Za × Zb) : lddCost μ ν p.1 p.2 ≤
        ∫⁻ q : Za × Zb, ENNReal.ofReal ((dist p.1 q.1 - dist p.2 q.2)^2) ∂η := by
      let f := fun q : Za × Zb => (dist p.1 q.1, dist p.2 q.2)
      have hf : Measurable f := by dsimp [f]; fun_prop
      have hγ : η.map f ∈ couplings (distLaw μ p.1) (distLaw ν p.2) := by
        constructor
        · rw [Measure.map_map measurable_fst hf, distLaw, ← hc.1, Measure.map_map (show Measurable (dist p.1) by fun_prop) measurable_fst]
          rfl
        · rw [Measure.map_map measurable_snd hf, distLaw, ← hc.2, Measure.map_map (show Measurable (dist p.2) by fun_prop) measurable_snd]
          rfl
      unfold lddCost w2sq
      refine (iInf₂_le (η.map f) hγ).trans ?_
      rw [lintegral_map (f := fun z : ℝ × ℝ => ENNReal.ofReal ((z.1-z.2)^2)) (by fun_prop) hf]
    have hld : lddLP μ ν η = 0 := by
      rcases eq_or_lt_of_le hβ.1 with hb|hb
      · rw [← hb] at hzero
        have hgw : gwCost η = 0 := by simpa [fusedCost] using hzero
        exact le_antisymm ((show lddLP μ ν η ≤ gwCost η from lintegral_mono cmp).trans hgw.le) bot_le
      · exact (mul_eq_zero.mp (add_eq_zero.mp hzero).2).resolve_left (ENNReal.ofReal_pos.mpr hb).ne'
    have hxη : ∀ᵐ p : Za × Zb ∂η, p.1 ∈ range x := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rw [hc.1]
      exact aeA x
    have hyη : ∀ᵐ p : Za × Zb ∂η, p.2 ∈ range y := by
      apply ae_of_ae_map measurable_snd.aemeasurable
      rw [hc.2, ← hν]
      exact aeB y
    have nonzero : ∀ᵐ p ∂η, η {p} ≠ 0 := by
      filter_upwards [hxη, hyη, ae_all_iff.mpr (fun i : Fin n => ae_all_iff.mpr (fun j : Fin n =>
        (show ∀ᵐ p ∂η, p = (x i,y j) → η {(x i,y j)} ≠ 0 by
          by_cases h : η {(x i,y j)} = 0
          · simpa [h, ae_iff] using h
          · exact Eventually.of_forall fun _ _ => h)))] with p hx hy h
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      have he : p = (x i,y j) := Prod.ext hi.symm hj.symm
      rw [he]
      exact h i j he
    have support : ∀ᵐ p : Za × Zb ∂η, p.2 = T p.1 := by
      filter_upwards [hxη, hyη, nonzero] with p hx hy hat
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      suffices he : i = j by rw [← hi, ← hj, he, hy]
      by_contra hij
      obtain ⟨k,hk⟩ := hgen i j hij
      have distinct (l : Fin n) : dist (x i) (x k) ≠ dist (y j) (y l) := by
        rw [hy,hy,hT.dist_eq]
        exact hk l
      have hp : lddCost μ ν p.1 p.2 ≠ 0 := by
        rw [lddCost, distLaw, distLaw, ← hi, ← hj, ← hν, mapDistA x _ (show Measurable (dist (x i)) by fun_prop), mapDistB y _ (show Measurable (dist (y j)) by fun_prop)]
        exact separate _ _ k distinct
      have hb := setLIntegral_le_lintegral (μ := η) ({p} : Set (Za × Zb))
        (fun q => lddCost μ ν q.1 q.2)
      rw [lintegral_singleton] at hb
      exact (mul_ne_zero hp hat) (le_antisymm (hb.trans hld.le) bot_le)
    change η = G
    have hmGraph : Measurable (fun z : Za => (z, T z)) := measurable_id.prodMk hT.continuous.measurable
    rw [← graph, inducedCoupling, ← hc.1, Measure.map_map hmGraph measurable_fst]
    calc
      η = η.map id := Measure.map_id.symm
      _ = η.map ((fun z : Za => (z, T z)) ∘ Prod.fst) := by
        apply Measure.map_congr
        filter_upwards [support] with p hp
        change p = (p.1, T p.1)
        exact Prod.ext rfl hp
  · rintro rfl
    refine ⟨marginal ξ, fun η' _ => ?_⟩
    change fusedCost β μ ν G ≤ _
    rw [hz]
    exact bot_le
where
  generic (hIso : Isometry (⇑fa)) :
      ∀ᵐ ξ ∂Pr, ∀ i j : Fin n, i ≠ j → ∃ k : Fin n, ∀ l : Fin n,
        dist (Xa i ξ) (Xa k ξ) ≠ dist (Xa j ξ) (Xa l ξ) := by
    classical
    have localDoubling (x : M) : ∃ U ∈ 𝓝 x, ∃ C : NNReal, ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ∀ y ∈ U, (μH[(d:ℝ)] : Measure M) (Metric.closedBall y (2*e)) ≤
          C * (μH[(d:ℝ)] : Measure M) (Metric.closedBall y e) := by
      clear! Za Zb Ω P n
      let ν : Measure M := μH[(d:ℝ)]
      let I := 𝓡∂ d
      haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d)) (fun u : M => TangentSpace I u) := by
        obtain ⟨g, hg, he⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
          (IB := 𝓡∂ d) (n := ∞) (F := EuclideanSpace ℝ (Fin d)) (E := fun u : M => TangentSpace (𝓡∂ d) u)
        exact ⟨g, hg.continuous, he⟩
      letI (t : EuclideanSpace ℝ (Fin d)) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) t) :=
        normedAddCommGroupTangentSpaceVectorSpace t
      letI (t : EuclideanSpace ℝ (Fin d)) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) t) :=
        normedSpaceTangentSpaceVectorSpace t
      let f := extChartAt I x
      obtain ⟨D,hD,hD'⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
      obtain ⟨R,hR,hR'⟩ :=
        Metric.mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x) hD')
      let V := Metric.ball (f x) R ∩ range I
      have hV : Convex ℝ V := (convex_ball _ _).inter I.convex_range
      have hinv : LipschitzOnWith D f.symm V := by
        intro u hu v hv
        let η := ContinuousAffineMap.lineMap (R := ℝ) u v
        let γ := f.symm ∘ η
        have hη (t : ℝ) (ht : t ∈ Icc 0 1) := hR' (hV.segment_subset hu hv (lineMap_mem_segment ℝ u v ht))
        have hs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 η (Icc 0 1) := by
          apply ContMDiff.contMDiffOn
          rw [contMDiff_iff_contDiff]
          exact ContinuousAffineMap.contDiff _
        have ht : MapsTo η (Icc 0 1) f.target := fun t ht => (hη t ht).1
        rw [IsRiemannianManifold.out (I := I)]
        apply (Manifold.riemannianEDist_le_pathELength (I := I) (γ := γ)
          ((contMDiffOn_extChartAt_symm x).comp hs ht) (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq])
          (by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one).trans
        rw [← lintegral_fderiv_lineMap_eq_edist, Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
          ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht'
        have hd := mfderivWithin_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (I := 𝓘(ℝ))
          (I'' := I) t (mdifferentiableWithinAt_extChartAt_symm (ht ht'))
          (hs.mdifferentiableOn one_ne_zero t ht') (ht.mono_right (extChartAt_target_subset_range x))
          ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr (uniqueDiffOn_Icc zero_lt_one t ht'))
        rw [show mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1 = _ from congr($hd 1), ContinuousLinearMap.comp_apply]
        apply (ContinuousLinearMap.le_opENorm _ _).trans
        gcongr
        · exact (hη t ht').2.le
        · simp only [mfderivWithin_eq_fderivWithin]
          rfl
      obtain ⟨C,hC,hC'⟩ := eventually_enorm_mfderiv_extChartAt_lt I x
      have hVmem : f ⁻¹' V ∈ 𝓝 x := by
        apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
        rw [show V = range I ∩ Metric.ball (f x) R by exact inter_comm _ _]
        exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hR)
      obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (inter_mem hC' (extChartAt_source_mem_nhds (I := I) x)) hVmem)
      have forward : LipschitzOnWith (2*C) f (Metric.ball x (a/8)) := by
        apply lipschitzOnWith_iff_dist_le_mul.mpr
        intro u hu v hv
        by_cases huv : u = v
        · simp [huv]
        have hdist := dist_pos.mpr huv
        have hlen : Manifold.riemannianEDist I u v < ENNReal.ofReal (2*dist u v) := by
          rw [← IsRiemannianManifold.out, edist_lt_ofReal]
          linarith
        obtain ⟨γ,h0,h1,hγ,hL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlen
        have stay (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ Metric.ball x a := by
          have A := Manifold.riemannianEDist_le_pathELength (I := I) (γ := γ) (x := u) (y := γ t)
            (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
          have B := A.trans_lt ((Manifold.pathELength_mono (I := I) (γ := γ) le_rfl ht.2).trans_lt hL)
          rw [← IsRiemannianManifold.out, edist_lt_ofReal] at B
          change dist u x < a/8 at hu
          change dist v x < a/8 at hv
          change dist (γ t) x < a
          linarith only [ha, hu, hv, B, dist_triangle_right u v x, dist_triangle_left (γ t) x u]
        have src (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ (chartAt (EuclideanHalfSpace d) x).source := by
          simpa only [extChartAt_source] using (ha' (stay t ht)).1.2
        let g := f ∘ γ
        have hg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 g (Icc 0 1) :=
          contMDiffOn_extChartAt.comp (I' := I) hγ (fun t ht => src t ht)
        have hbound : ‖g 1 - g 0‖ₑ ≤ C * Manifold.pathELength I γ 0 1 := by
          calc
            _ ≤ ∫⁻ t in Icc (0:ℝ) 1, ‖derivWithin g (Icc 0 1) t‖ₑ := by
              apply enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
              rwa [← contMDiffOn_iff_contDiffOn]
            _ = ∫⁻ t in Icc (0:ℝ) 1, ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) g (Icc 0 1) t 1‖ₑ := by
              simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
              rfl
            _ ≤ ∫⁻ t in Icc (0:ℝ) 1, C * ‖mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t 1‖ₑ := by
              apply setLIntegral_mono' measurableSet_Icc
              intro t ht
              have H := mfderiv_comp_mfderivWithin t (mdifferentiableAt_extChartAt (I := I) (x := x) (src t ht))
                (hγ.mdifferentiableOn one_ne_zero t ht)
                (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht))
              rw [show mfderivWithin 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) g (Icc 0 1) t 1 = _ from congr($H 1), ContinuousLinearMap.comp_apply]
              apply (ContinuousLinearMap.le_opENorm _ _).trans
              apply mul_le_mul_left
              exact le_of_lt (ha' (stay t ht)).1.1
            _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
        have hfinal := hbound.trans (mul_le_mul_right hL.le (C : ℝ≥0∞))
        rw [← edist_eq_enorm_sub] at hfinal
        simp only [g, Function.comp_apply, h1, h0, edist_dist] at hfinal
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p := (C:ℝ)) C.2,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
        simp only [NNReal.coe_mul, NNReal.coe_ofNat]
        linarith only [hfinal, dist_comm (f u) (f v)]
      let K : NNReal := 2*C
      let L : NNReal := 1 + 2*D*K
      have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (le_add_of_nonneg_right (show (0:NNReal) ≤ 2*D*K from bot_le))
      have hLpos : (0:ℝ) < L := lt_of_lt_of_le zero_lt_one hL1
      refine ⟨Metric.ball x (a/32), Metric.ball_mem_nhds _ (by linarith), D^d * L^d * K^d, ?_⟩
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < a/32 by linarith))] with e he he'
      intro y hy
      change 0 < e at he
      change e < a/32 at he'
      change dist y x < a/32 at hy
      let B := Metric.closedBall y (2*e)
      let A := Metric.closedBall y e
      have hB : B ⊆ Metric.ball x (a/8) := by
        intro u hu
        change dist u y ≤ 2*e at hu
        change dist u x < a/8
        linarith [dist_triangle u y x]
      have hA : A ⊆ B := Metric.closedBall_subset_closedBall (by linarith)
      have hyB : y ∈ B := Metric.mem_closedBall_self (by positivity)
      have hh (u : M) (hu : u ∈ B) := ha' (Metric.ball_subset_ball (show a/8 ≤ a by linarith) (hB hu))
      have hcontract (u : M) (hu : u ∈ B) :
          AffineMap.homothety (f y) (L:ℝ)⁻¹ (f u) ∈ f '' A := by
        let w := AffineMap.homothety (f y) (L:ℝ)⁻¹ (f u)
        have hw : w ∈ V := by
          rw [show w = _ from AffineMap.homothety_eq_lineMap (f y) (L:ℝ)⁻¹ (f u)]
          exact hV.segment_subset (hh y hyB).2 (hh u hu).2
            (lineMap_mem_segment ℝ _ _ ⟨inv_nonneg.mpr hLpos.le, inv_le_one_of_one_le₀ hL1⟩)
        refine ⟨f.symm w, ?_, f.right_inv (hR' hw).1⟩
        have hi := hinv.dist_le_mul w hw (f y) (hh y hyB).2
        rw [f.left_inv (hh y hyB).1.2, show dist w (f y) = (L:ℝ)⁻¹ * dist (f u) (f y) by
          simp [w, dist_homothety_center, Real.norm_eq_abs, abs_of_pos hLpos, dist_comm (f y) (f u)]] at hi
        have hf := forward.dist_le_mul u (hB hu) y (hB hyB)
        change dist (f u) (f y) ≤ K * dist u y at hf
        change dist u y ≤ 2*e at hu
        change dist (f.symm w) y ≤ e
        apply hi.trans
        calc
          _ ≤ (D:ℝ) * ((L:ℝ)⁻¹ * (K * (2*e))) := by
            gcongr
            exact hf.trans (mul_le_mul_of_nonneg_left hu K.2)
          _ ≤ e := by
            field_simp [hLpos.ne']
            dsimp [L]
            push_cast
            nlinarith
      let T := AffineMap.homothety (f y) (L:ℝ) '' (f '' A)
      have sub : f '' B ⊆ T := by
        rintro w ⟨u,hu,rfl⟩
        refine ⟨_,hcontract u hu, ?_⟩
        rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ hLpos.ne']
        simp
      have hBim : f.symm '' (f '' B) = B := by
        ext u
        constructor
        · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
          rwa [f.left_inv (hh b hb).1.2]
        · intro hu
          exact ⟨_,⟨u,hu,rfl⟩,f.left_inv (hh u hu).1.2⟩
      have hi := (hinv.mono (show f '' B ⊆ V by rintro _ ⟨u,hu,rfl⟩; exact (hh u hu).2)).hausdorffMeasure_image_le
        (show (0:ℝ) ≤ d by positivity)
      rw [hBim] at hi
      have hf := (forward.mono (hA.trans hB)).hausdorffMeasure_image_le (show (0:ℝ) ≤ d by positivity)
      have ht := hausdorffMeasure_homothety_image (show (0:ℝ) ≤ d by positivity) (f y) hLpos.ne' (f '' A)
      change (μH[(d:ℝ)] : Measure _) T = _ at ht
      have bound := hi.trans (mul_le_mul_right (measure_mono sub) _)
      rw [ht] at bound
      simp only [ENNReal.rpow_natCast, NNReal.rpow_natCast, ENNReal.smul_def, smul_eq_mul] at bound hf
      change ν B ≤ _ 
      calc
        _ ≤ _ := bound
        _ ≤ (D:ℝ≥0∞)^d * (↑(‖(L:ℝ)‖₊ ^ d) * ((K:ℝ≥0∞)^d * ν A)) := by gcongr
        _ = _ := by simp [Real.nnnorm_of_nonneg hLpos.le, ← mul_assoc, ν, A]
    obtain ⟨ρ, hρ, rfl⟩ := hP
    have : NullSingletonClass (μH[(d : ℝ)] : Measure M) :=
      MeasureTheory.Measure.nullSingletonClass_hausdorff M (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
    have hatom (x : M) : densityMeasure d ρ {x} = 0 := by
      exact withDensity_absolutelyContinuous _ _ (measure_singleton x)
    have hlatent (x : Za) : latentLaw (densityMeasure d ρ) fa {x} = 0 := by
      unfold latentLaw
      rw [Measure.map_apply fa.symm.continuous.measurable (measurableSet_singleton x)]
      convert hatom (fa x) using 2
      ext y
      change fa.symm y = x ↔ y = fa x
      exact fa.toEquiv.symm_apply_eq
    let : CompactSpace Za := fa.symm.toHomeomorph.compactSpace
    let μ := latentLaw (densityMeasure d ρ) fa
    have : IsProbabilityMeasure μ :=
      Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable
    suffices hedges : ∀ᵐ ξ ∂Pr, ∀ i j k l : Fin n, i < j → k < l → (i,j) ≠ (k,l) →
        dist (Xa i ξ) (Xa j ξ) ≠ dist (Xa k ξ) (Xa l ξ) by
      filter_upwards [hedges] with ξ he
      have endpoints (a b c e : Fin n) (hab : a ≠ b) (hce : c ≠ e)
          (hd : dist (Xa a ξ) (Xa b ξ) = dist (Xa c ξ) (Xa e ξ)) :
          (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
        have ordered (i j k l : Fin n) (hij : i < j) (hkl : k < l)
            (h : dist (Xa i ξ) (Xa j ξ) = dist (Xa k ξ) (Xa l ξ)) : i = k ∧ j = l := by
          apply Prod.mk.inj
          exact Classical.byContradiction fun ne => he i j k l hij hkl ne h
        rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hce with hce | hce
        · exact Or.inl (ordered a b c e hab hce hd)
        · rw [dist_comm (Xa c ξ)] at hd
          exact Or.inr (ordered a b e c hab hce hd)
        · rw [dist_comm (Xa a ξ)] at hd
          exact Or.inr (ordered b a c e hab hce hd).symm
        · rw [dist_comm (Xa a ξ), dist_comm (Xa c ξ)] at hd
          exact Or.inl (ordered b a e c hab hce hd).symm
      have third (i j : Fin n) := Fin.exists_ne_and_ne_of_two_lt i j hn
      have hinj : Function.Injective (fun i => Xa i ξ) := by
        intro i j h
        by_contra hij
        obtain ⟨k,hki,hkj⟩ := third i j
        rcases endpoints i k j k hki.symm hkj.symm (congrArg (fun u => dist u (Xa k ξ)) h) with e | e
        · exact hij e.1
        · exact hki e.1.symm
      intro i j hij
      obtain ⟨k,hki,hkj⟩ := third i j
      refine ⟨k, fun l hd => ?_⟩
      by_cases hjl : j = l
      · subst l
        rw [dist_self] at hd
        exact hki (hinj (dist_eq_zero.mp hd)).symm
      rcases endpoints i k j l hki.symm hjl hd with h | h
      · exact hij h.1
      · exact hkj h.2
    suffices sphereNull : ∀ z r, μ (Metric.sphere z r) = 0 by
      have avoid (a b c e : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
          ∀ᵐ ξ ∂Pr, dist (Xa a ξ) (Xa b ξ) ≠ dist (Xa c ξ) (Xa e ξ) := by
        let S := Finset.univ.erase a
        let Y := fun ξ (s : ↥S) => Xa s ξ
        let B : ↥S := ⟨b, by simpa [S] using hab.symm⟩
        let C : ↥S := ⟨c, by simpa [S] using hac.symm⟩
        let E : ↥S := ⟨e, by simpa [S] using hae.symm⟩
        have hY : Measurable Y := measurable_pi_lambda _ fun s => hXm s
        have hi : IndepFun Y (Xa a) Pr := by
          have H := hXind.indepFun_finset S {a} (by simp [S]) hXm
          exact H.comp measurable_id (measurable_pi_apply (⟨a, by simp⟩ : ↥({a} : Finset (Fin n))))
        have hm := hi.map_prod_eq_prod_map_map hY.aemeasurable (hXm a).aemeasurable
        rw [hXlaw a] at hm
        let G := fun p : (↥S → Za) × Za => dist p.2 (p.1 B) ≠ dist (p.1 C) (p.1 E)
        have hg : MeasurableSet {p | G p} := by
          exact (isClosed_eq (f := fun p : (↥S → Za) × Za => dist p.2 (p.1 B))
            (g := fun p => dist (p.1 C) (p.1 E)) (by fun_prop) (by fun_prop)).isOpen_compl.measurableSet
        have hp : ∀ᵐ p ∂(Pr.map Y).prod μ, G p := by
          apply (Measure.ae_prod_iff_ae_ae hg).mpr
          apply Eventually.of_forall
          intro y
          rw [ae_iff]
          simpa only [G, not_ne_iff, Metric.sphere] using sphereNull (y B) (dist (y C) (y E))
        rw [← hm] at hp
        exact (ae_map_iff (hY.prodMk (hXm a)).aemeasurable hg).mp hp
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      apply ae_all_iff.mpr
      intro k
      apply ae_all_iff.mpr
      intro l
      by_cases H : i < j ∧ k < l ∧ (i,j) ≠ (k,l)
      · obtain ⟨hij,hkl,hp⟩ := H
        by_cases hi : i ≠ k ∧ i ≠ l
        · filter_upwards [avoid i j k l hij.ne hi.1 hi.2] with ξ h using fun _ _ _ => h
        · have hj : j ≠ k ∧ j ≠ l := by grind
          filter_upwards [avoid j i k l hij.ne.symm hj.1 hj.2] with ξ h
          exact fun _ _ _ => by rwa [dist_comm (Xa i ξ)]
      · exact Eventually.of_forall fun ξ h1 h2 h3 => (H ⟨h1,h2,h3⟩).elim
    intro z r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have he : Metric.sphere z r = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun y hy => (not_lt_of_ge (dist_nonneg : 0 ≤ dist y z)) ((Metric.mem_sphere.mp hy).trans_lt hr)
      simp [he]
    · simpa using hlatent z
    change (densityMeasure d ρ).map fa.symm (Metric.sphere z r) = 0
    rw [Measure.map_apply fa.symm.continuous.measurable Metric.isClosed_sphere.measurableSet]
    have hpre : fa.symm ⁻¹' Metric.sphere z r = Metric.sphere (fa z) r := by
      ext y
      change dist (fa.symm y) z = r ↔ dist y (fa z) = r
      rw [← hIso.dist_eq (fa.symm y) z, fa.apply_symm_apply]
    rw [hpre]
    let p := fa z
    have holes (y : M) (hy : y ∈ Metric.sphere p r) (s : ℝ) (hs : 0 < s) (hsr : 2*s < r) :
        ∃ w, y ∈ Metric.closedBall w (3*s) ∧
          Metric.sphere p r ∩ Metric.closedBall w s = ∅ := by
      have hy' : dist p y = r := (dist_comm _ _).trans (Metric.mem_sphere.mp hy)
      have hlen : Manifold.riemannianEDist (𝓡∂ d) p y < ENNReal.ofReal (r+s) := by
        rw [← IsRiemannianManifold.out, edist_lt_ofReal, hy']
        linarith
      obtain ⟨γ,h0,h1,hγ,hL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlen
      have hc : ContinuousOn (fun t => dist p (γ t)) (Icc 0 1) :=
        (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
      have H := intermediate_value_Icc zero_le_one hc
      obtain ⟨t,ht,he⟩ := H (show r-2*s ∈ Icc (dist p (γ 0)) (dist p (γ 1)) by
        rw [h0,h1,hy',dist_self]; constructor <;> linarith)
      let w := γ t
      change dist p w = r-2*s at he
      have A := Manifold.riemannianEDist_le_pathELength (I := 𝓡∂ d)
        (hγ.mono (Icc_subset_Icc_right ht.2)) h0 (show γ t = w from rfl) ht.1
      have B := Manifold.riemannianEDist_le_pathELength (I := 𝓡∂ d)
        (hγ.mono (Icc_subset_Icc_left ht.1)) (show γ t = w from rfl) h1 ht.2
      have AB := (add_le_add A B).trans_lt ((Manifold.pathELength_add (I := 𝓡∂ d) (γ := γ) ht.1 ht.2).trans_lt hL)
      rw [← IsRiemannianManifold.out, ← IsRiemannianManifold.out, edist_dist, edist_dist,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (by linarith)] at AB
      refine ⟨w, ?_, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      · change dist y w ≤ 3*s
        rw [dist_comm]; linarith
      · intro u hu
        have hu1 := Metric.mem_sphere.mp hu.1
        have hu2 := Metric.mem_closedBall.mp hu.2
        linarith [dist_triangle u w p, dist_comm w p]
    apply withDensity_absolutelyContinuous
    let ν : Measure M := μH[(d : ℝ)]
    obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set M))
      ⟨p, mem_univ _⟩ hρ.1.continuous.continuousOn
    have hlower : (ENNReal.ofReal (ρ x₀)) • ν ≤ densityMeasure d ρ := by
      rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (isMinOn_univ_iff.mp hmin x))
    haveI : IsFiniteMeasure ν := by
      constructor
      apply lt_top_iff_ne_top.mpr
      intro htop
      have hbad := hlower (univ : Set M)
      simpa [Measure.smul_apply, htop, ENNReal.ofReal_ne_zero_iff.mpr (hρ.2 x₀)] using hbad
    suffices hdbl : IsUnifLocDoublingMeasure ν by
      letI := hdbl
      apply ae_restrict_eq_bot.mp
      apply eventually_false_iff_eq_bot.mp
      filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div ν (Metric.sphere p r) 3,
        ae_restrict_mem (μ := ν) Metric.isClosed_sphere.measurableSet] with y hy hym
      let w (s : ℝ) := if h : 0 < s ∧ 2*s < r then (holes y hym s h.1 h.2).choose else y
      have hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), y ∈ Metric.closedBall (w s) (3*s) ∧
          Metric.sphere p r ∩ Metric.closedBall (w s) s = ∅ := by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show (0:ℝ) < r/2 by linarith))] with s hs hsr
        have H : 0 < s ∧ 2*s < r := ⟨hs, by change s < r/2 at hsr; linarith⟩
        simpa only [w, dif_pos H] using (holes y hym s H.1 H.2).choose_spec
      have hlim := hy w id tendsto_id (hw.mono fun s h => h.1)
      have hzero : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) := by
        apply hlim.congr'
        filter_upwards [hw] with s h
        simp [h.2]
      exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hzero)
    suffices hloc : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ C : NNReal, ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ∀ y ∈ U, ν (Metric.closedBall y (2*e)) ≤ C * ν (Metric.closedBall y e) by
      choose U hU C hC using hloc
      obtain ⟨t,ht⟩ := finite_cover_nhds hU
      refine ⟨⟨t.sup C, ?_⟩⟩
      filter_upwards [(eventually_all_finset t).mpr fun i _ => hC i] with e he
      intro y
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (ht.symm ▸ (mem_univ y))
      exact (he i hi y hy).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (Finset.le_sup hi)) _)
    exact localDoubling

end IdentifiableAlignment
