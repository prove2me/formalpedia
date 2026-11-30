-- Prove2me | solution 1 for DisentanglementImpossibility.impossibility_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:23:36.771198+00:00
-- url     : https://prove2.me/submissions/c2f946f6-f0c5-45d8-893b-d7b629257df2

import Mathlib
import Definitions.hex_16.hex_19.Def_DisentanglementImpossibility_Basic

open MeasureTheory ProbabilityTheory

namespace DisentanglementImpossibility

theorem _root_.solution {d : ℕ} (hd : 1 < d) (μ : Fin d → Measure ℝ)
    (hμ : IsFactorizedDensity μ) :
    ∃ f : ℕ → (Fin d → ℝ) → Fin d → ℝ,
      (∀ m n, m ≠ n → ∃ u ∈ (latentLaw μ).support, f m u ≠ f n u) ∧
      ∀ n,
        Measurable (f n) ∧
        Set.BijOn (f n) (latentLaw μ).support (latentLaw μ).support ∧
        (∀ i j, ∀ᵐ u ∂(latentLaw μ), partialDerivWithin (f n) (latentLaw μ).support i j u ≠ 0) ∧
        (∀ u ∈ (latentLaw μ).support,
          latentLaw μ {z | z ≤ u} = latentLaw μ {z | f n z ≤ u}) := by
  classical
  have matrices :
      (∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (∑ i, householderVec d α i ^ 2 = 1) ∧
        householderMat d α ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        (∀ i j, householderMat d α i j ≠ 0)) ∧
      Set.InjOn (householderMat d) (Set.Ioo (0 : ℝ) (1 / 2)) := by
    classical
    have hd1 : (0:ℝ) < (d:ℝ) - 1 := by
      have : (2:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hA : ∀ α, ∀ i j, householderMat d α i j =
        (if i = j then 1 else 0) - 2 * (householderVec d α i * householderVec d α j) := by
      intro α i j
      simp [householderMat, Matrix.one_apply, Matrix.vecMulVec_apply]
    have hmul : ∀ α, ∀ i, householderVec d α i * householderVec d α i = Real.sqrt α * Real.sqrt α ∨
        householderVec d α i * householderVec d α i =
          Real.sqrt ((1 - α) / ((d : ℝ) - 1)) * Real.sqrt ((1 - α) / ((d : ℝ) - 1)) := by
      intro α i
      unfold householderVec
      split_ifs <;> simp
    have hsq : ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i,
        householderVec d α i ^ 2 = if i.val = 0 then α else (1 - α) / ((d : ℝ) - 1) := by
      intro α hα i
      unfold householderVec
      split_ifs
      · exact Real.sq_sqrt hα.1.le
      · exact Real.sq_sqrt (div_nonneg (by linarith [hα.2]) hd1.le)
    have hpos : ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i, 0 < householderVec d α i := by
      intro α hα i
      unfold householderVec
      split_ifs
      · exact Real.sqrt_pos.mpr hα.1
      · exact Real.sqrt_pos.mpr (div_pos (by linarith [hα.2]) hd1)
    have hsum : ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∑ i, householderVec d α i ^ 2 = 1 := by
      intro α hα
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [Fin.sum_univ_succ]
      simp only [hsq α hα, Fin.val_zero, Fin.val_succ, if_pos, Nat.succ_ne_zero, if_false,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have he : (0:ℝ) < e := by
        have : 1 ≤ e := by omega
        exact_mod_cast this
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
    refine ⟨fun α hα => ⟨hsum α hα, ?_, ?_⟩, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.star_apply, star_trivial, Matrix.transpose_apply, Matrix.conjTranspose_apply, hA]
      set v := householderVec d α
      have hs : ∑ x, v x ^ 2 = 1 := hsum α hα
      have hk : ∀ k, ((if i = k then (1:ℝ) else 0) - 2 * (v i * v k)) *
          ((if j = k then (1:ℝ) else 0) - 2 * (v j * v k)) =
          (if i = k then (if j = k then (1:ℝ) else 0) else 0) - 2 * v j * (if i = k then v k else 0)
            - 2 * v i * (if j = k then v k else 0) + 4 * (v i * v j) * v k ^ 2 := by
        intro k; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun k _ => hk k]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, hs, Matrix.one_apply]
      split_ifs with h1 h2 h2 <;> subst_vars <;> first | ring1 | (exfalso; simp_all)
    · intro i j
      rw [hA]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, ← sq, hsq α hα]
        split_ifs
        · linarith [hα.2]
        · intro h
          have h2 : (d:ℝ) = 3 - 2 * α := by
            field_simp at h; linarith
          have h3 : 2 < d := by
            have : (2:ℝ) < d := by linarith [hα.2]
            exact_mod_cast this
          have h4 : d < 3 := by
            have : (d:ℝ) < 3 := by linarith [hα.1]
            exact_mod_cast this
          omega
      · rw [if_neg hij]
        have := mul_pos (hpos α hα i) (hpos α hα j)
        linarith
    · intro α hα β hβ h
      have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
      rw [hA, hA] at this
      simp only [householderVec, if_true] at this
      rw [Real.mul_self_sqrt hα.1.le, Real.mul_self_sqrt hβ.1.le] at this
      linarith
  let α (n : ℕ) : ℝ := 1 / ((n : ℝ) + 3)
  have hi (n : ℕ) : α n ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    dsimp [α]
    constructor
    · positivity
    · apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have distinct : Function.Injective (fun n => householderMat d (α n)) := by
    intro m n h
    have eq := matrices.2 (hi m) (hi n) h
    simp [α] at eq
    exact_mod_cast eq
  let P := latentLaw μ
  let S := P.support
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).1
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  let k : Fin d := ⟨0,by omega⟩
  letI : NullSingletonClass (μ k) := ⟨fun x => (hμ k).2 (measure_singleton x)⟩
  letI : NullSingletonClass P := Measure.pi_nullSingletonClass (μ := μ) k
  have hinf : S.Infinite := by
    intro h
    have h1 : ∀ᵐ x ∂P, x ∈ S := Measure.support_mem_ae
    have h2 : ∀ᵐ x ∂P, x ∉ S := h.countable.ae_notMem P
    obtain ⟨x,hx,hx'⟩ := (Filter.Eventually.and h1 h2).exists
    exact hx' hx
  letI : Infinite S := Set.infinite_coe_iff.mpr hinf
  let a := Infinite.natEmbedding S
  let b (n : ℕ) : Fin d → ℝ := (a n).val
  have hb (n : ℕ) : b n ∈ S := (a n).property
  suffices single : ∃ g : (Fin d → ℝ) → Fin d → ℝ, Measurable g ∧ Set.BijOn g S S ∧
      (∀ i j, ∀ᵐ u ∂P, partialDerivWithin g S i j u ≠ 0) ∧
      (∀ u ∈ S, P {z | z ≤ u} = P {z | g z ≤ u}) by
    obtain ⟨g, hm, hbij, hder, hlaw⟩ := single
    let τ (n : ℕ) := Equiv.swap (b 0) (b (n+1))
    have hτ (n : ℕ) : Set.BijOn (τ n) S S := Equiv.swap_bijOn_self (iff_of_true (hb _) (hb _))
    refine ⟨fun n => g ∘ τ n, ?_, ?_⟩
    · intro m n hmn
      refine ⟨b 0, hb 0, ?_⟩
      simp only [Function.comp_apply, τ, Equiv.swap_apply_left]
      intro h
      have eq := hbij.injOn (hb _) (hb _) h
      exact hmn (Nat.add_right_cancel (a.injective (Subtype.ext eq)))
    · intro n
      have hmτ : Measurable (τ n) := by
        change Measurable (fun x => Equiv.swap (b 0) (b (n+1)) x)
        simp only [Equiv.swap_apply_def]
        exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_id)
      refine ⟨hm.comp hmτ, hbij.comp (hτ n), ?_, ?_⟩
      · intro i j
        filter_upwards [hder i j, P.ae_ne (b 0), P.ae_ne (b (n+1))] with u hu h0 hn
        have ht : Filter.Tendsto (fun t => Function.update u j t) (nhds (u j)) (nhds u) := by
          simpa using ((continuous_const.update j continuous_id :
            Continuous fun t => Function.update u j t).continuousAt (x := u j)).tendsto
        have e : (fun t => (g ∘ τ n) (Function.update u j t) i) =ᶠ[nhds (u j)]
            (fun t => g (Function.update u j t) i) := by
          filter_upwards [ht (isOpen_ne.mem_nhds h0),ht (isOpen_ne.mem_nhds hn)] with t h0' hn'
          simp [τ, Equiv.swap_apply_of_ne_of_ne h0' hn']
        exact e.derivWithin_eq_of_nhds.trans_ne hu
      · intro u hu
        apply (hlaw u hu).trans
        apply measure_congr
        filter_upwards [P.ae_ne (b 0), P.ae_ne (b (n+1))] with z hz hz'
        change (g z ≤ u) = (g (τ n z) ≤ u)
        rw [show τ n z = z from Equiv.swap_apply_of_ne_of_ne hz hz']
  have countableAmbiguous (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Set.Countable {x ∈ ν.support | ∃ y, y ≠ x ∧ cdf ν y = cdf ν x} := by
    let F := cdf ν
    have strictAcross {a x b : ℝ} (hx : x ∈ ν.support) (ha : a < x) (hb : x < b) :
        F a < F b := by
      have hpos := (Measure.mem_support_iff_forall x).mp hx (Set.Ioc a b)
        (Filter.mem_of_superset (Ioo_mem_nhds ha hb) Set.Ioo_subset_Ioc_self)
      rw [← measure_cdf ν, StieltjesFunction.measure_Ioc] at hpos
      exact sub_pos.mp (ENNReal.ofReal_pos.mp hpos)
    let L (q : ℚ) := {x ∈ ν.support | (q : ℝ) < x ∧ F q = F x}
    let R (q : ℚ) := {x ∈ ν.support | x < (q : ℝ) ∧ F q = F x}
    have hL (q : ℚ) : (L q).Subsingleton := by
      intro x hx y hy
      rcases lt_trichotomy x y with h | h | h
      · exact False.elim ((strictAcross hx.1 hx.2.1 h).ne hy.2.2)
      · exact h
      · exact False.elim ((strictAcross hy.1 hy.2.1 h).ne hx.2.2)
    have hR (q : ℚ) : (R q).Subsingleton := by
      intro x hx y hy
      rcases lt_trichotomy x y with h | h | h
      · exact False.elim ((strictAcross hy.1 h hy.2.1).ne hx.2.2.symm)
      · exact h
      · exact False.elim ((strictAcross hx.1 h hx.2.1).ne hy.2.2.symm)
    apply ((Set.countable_iUnion fun q => (hL q).countable).union
      (Set.countable_iUnion fun q => (hR q).countable)).mono
    rintro x ⟨hx, y, hne, he⟩
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn h
      exact Or.inl (Set.mem_iUnion.mpr ⟨q, hx, hqx, le_antisymm
        ((monotone_cdf ν) hqx.le) (he ▸ (monotone_cdf ν) hyq.le)⟩)
    · obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn h
      exact Or.inr (Set.mem_iUnion.mpr ⟨q, hx, hxq, le_antisymm
        ((he ▸ (monotone_cdf ν) hqy.le)) ((monotone_cdf ν) hxq.le)⟩)
  have primitive (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) (x : ℝ) :
      cdf ν x = cdf ν 0 + ∫ t in (0 : ℝ)..x, (ν.rnDeriv volume t).toReal := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hac, Measure.setIntegral_toReal_rnDeriv hac,
      cdf_eq_real, cdf_eq_real]
    ring
  have inv (ν : Measure ℝ) (v x : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) : quantile ν v ≤ x ↔ v ≤ cdf ν x := by
    let S := {y : ℝ | v ≤ cdf ν y}
    obtain ⟨lo,hlo⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hv.1)).exists
    obtain ⟨hi,hhi⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hv.2)).exists
    have hne : S.Nonempty := ⟨hi, hhi.le⟩
    have hbdd : BddBelow S := ⟨lo, fun y hy => by
      by_contra! hh
      exact (not_le_of_gt hlo) (hy.trans ((monotone_cdf ν) hh.le))⟩
    have hlim : v ≤ cdf ν (sInf S) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds
        (((cdf ν).right_continuous (sInf S)).mono Set.Ioi_subset_Ici_self : ContinuousWithinAt _ _ _)
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨z,hz,hzy⟩ := (csInf_lt_iff hbdd hne).mp (show sInf S < y from hy)
      exact hz.trans ((monotone_cdf ν) hzy.le)
    unfold quantile
    exact ⟨fun h => hlim.trans ((monotone_cdf ν) h), fun h => csInf_le hbdd (show x ∈ S from h)⟩
  have quantileImage (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      (quantile ν '' Set.Ioo 0 1 ⊆ ν.support) ∧
      Set.Countable (ν.support \ (quantile ν '' Set.Ioo 0 1)) ∧
      Set.BijOn (cdf ν) (quantile ν '' Set.Ioo 0 1) (Set.Ioo 0 1) := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume := Measure.integrable_toReal_rnDeriv
    have hc : Continuous (cdf ν) := by
      rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
      exact continuous_const.add (hf.continuous_primitive 0)
    have identity (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) : cdf ν (quantile ν w) = w := by
      apply le_antisymm _ ((inv ν w _ hw).mp le_rfl)
      by_contra! h
      have hleft : ∀ᶠ x in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), x < quantile ν w := self_mem_nhdsWithin
      have hmore : ∀ᶠ x in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), w < cdf ν x :=
        nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt h)
      obtain ⟨x,hx,hv⟩ := (Filter.Eventually.and hleft hmore).exists
      exact hx.not_ge ((inv ν w x hw).mpr hv.le)
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w,hw,rfl⟩
      apply (Measure.mem_support_iff_forall _).mpr
      intro B hB
      obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
      apply lt_of_lt_of_le _ (measure_mono (s := Set.Ioc a (quantile ν w))
        (fun y hy => hab ⟨hy.1, hy.2.trans_lt hb⟩))
      rw [show ν (Set.Ioc a (quantile ν w)) = _ from
        (congrArg (fun m : Measure ℝ => m (Set.Ioc a (quantile ν w))) (measure_cdf ν).symm).trans
          ((cdf ν).measure_Ioc _ _), identity w hw]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_of_not_ge
        (fun hh => ha.not_ge ((inv ν w a hw).mpr hh))))
    · apply (countableAmbiguous ν).mono
      rintro x ⟨hx,hout⟩
      refine ⟨hx,?_⟩
      by_cases hl : 0 < cdf ν x
      · by_cases hr : cdf ν x < 1
        · have h := identity _ ⟨hl,hr⟩
          exact ⟨_,fun eq => hout ⟨_,⟨hl,hr⟩,eq⟩,h⟩
        · refine ⟨x+1,by linarith,le_antisymm ((cdf_le_one _ _).trans (le_of_not_gt hr))
            ((monotone_cdf _) (by linarith))⟩
      · refine ⟨x-1,by linarith,le_antisymm ((monotone_cdf _) (by linarith))
          ((le_of_not_gt hl).trans (cdf_nonneg _ _))⟩
    · refine ⟨?_,?_,?_⟩
      · rintro _ ⟨w,hw,rfl⟩
        simpa [identity w hw] using hw
      · rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩ h
        rw [identity w hw,identity v hv] at h
        rw [h]
      · intro w hw
        exact ⟨_,⟨w,hw,rfl⟩,identity w hw⟩
  have selectDistinct {E : Type} [Countable E] (T : E → Set ℝ) (hT : ∀ i, (T i).Infinite) :
      ∃ v : E → ℝ, Function.Injective v ∧ ∀ i, v i ∈ T i := by
    cases isEmpty_or_nonempty E with
    | inl h => exact ⟨isEmptyElim,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨idx,hidx⟩ := Countable.exists_injective_nat E
      let A (n : ℕ) := T (Function.invFun idx n)
      let chooseNext (n : ℕ) (g : (k : ℕ) → k < n → ℝ) :=
        ((hT (Function.invFun idx n)).exists_notMem_finite
          (Set.finite_range (fun k : Fin n => g k.val k.isLt))).choose
      let v (n : ℕ) : ℝ := Nat.strongRecOn n chooseNext
      have hv (n : ℕ) : v n ∈ A n ∧ ∀ k < n, v k ≠ v n := by
        have hs := ((hT (Function.invFun idx n)).exists_notMem_finite
          (Set.finite_range (fun k : Fin n => v k.val))).choose_spec
        have eq : v n = chooseNext n (fun k _ => v k) := Nat.strongRecOn_eq chooseNext n
        refine ⟨eq ▸ hs.1, ?_⟩
        intro k hk he
        exact hs.2 ⟨⟨k,hk⟩, he.trans eq⟩
      have inj : Function.Injective v := by
        intro m n he
        rcases lt_trichotomy m n with h | h | h
        · exact ((hv n).2 _ h he).elim
        · exact h
        · exact ((hv m).2 _ h he.symm).elim
      exact ⟨v ∘ idx, inj.comp hidx, fun i => by
        simpa [A,Function.leftInverse_invFun hidx i] using (hv (idx i)).1⟩
  have smallChains (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      let G := quantile ν '' Set.Ioo 0 1
      let E := ν.support \ G
      ∀ δ : E × ℕ → ℝ, (∀ k, 0 < δ k) →
      ∃ z : E × ℕ → ℝ, Function.Injective z ∧
        (∀ i : E, z (i,0) = i.val) ∧ (∀ i k, z (i,k+1) ∈ G) ∧
        ∀ i k, |z (i,k+1) - z (i,k)| < δ (i,k) ∧
          |cdf ν (z (i,k+1)) - cdf ν (z (i,k))| < δ (i,k) := by
    let G := quantile ν '' Set.Ioo 0 1
    let E := ν.support \ G
    change ∀ δ : E × ℕ → ℝ, _
    intro δ hδ
    obtain ⟨hG,hE,_⟩ := quantileImage ν hac
    letI : Countable E := hE.to_subtype
    letI : NullSingletonClass ν := ⟨fun x => hac (measure_singleton x)⟩
    have hcont : Continuous (cdf ν) := by
      rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
      exact continuous_const.add (Measure.integrable_toReal_rnDeriv.continuous_primitive 0)
    let rad (i : E) (n : ℕ) := min (δ (i,n)) (δ (i,n+1)) / 2
    let T (p : E × ℕ) := {x ∈ G | |x-p.1.val| < rad p.1 p.2 ∧
        |cdf ν x - cdf ν p.1.val| < rad p.1 p.2}
    have hT (p : E × ℕ) : (T p).Infinite := by
      intro hfin
      have hr : 0 < rad p.1 p.2 := half_pos (lt_min (hδ _) (hδ _))
      let B := Metric.ball p.1.val (rad p.1 p.2) ∩
        (cdf ν) ⁻¹' Metric.ball (cdf ν p.1.val) (rad p.1 p.2)
      have hB : B ∈ nhds p.1.val := Filter.inter_mem (Metric.ball_mem_nhds _ hr)
        (hcont.continuousAt (Metric.ball_mem_nhds _ hr))
      have hp := (Measure.mem_support_iff_forall _).mp p.1.property.1 B hB
      obtain ⟨x,hx,hs,hne,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (p := fun x => x ∈ ν.support ∧ x ∉ E ∧ x ∉ T p) hp.ne'
        (ae_restrict_of_ae ((show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).and ((hE.ae_notMem ν).and (hfin.countable.ae_notMem ν))))
      apply ht
      refine ⟨by by_contra hh; exact hne ⟨hs,hh⟩,?_⟩
      simpa [B,Metric.mem_ball,Real.dist_eq] using hx
    obtain ⟨v,hv,ht⟩ := selectDistinct T hT
    let z : E × ℕ → ℝ := fun (i,n) => match n with
      | 0 => i.val
      | k+1 => v (i,k)
    have inj : Function.Injective z := by
      rintro ⟨i,k⟩ ⟨j,l⟩ he
      cases k with
      | zero =>
        cases l with
        | zero => exact Prod.ext (Subtype.ext he) rfl
        | succ l =>
          change i.val = v (j,l) at he
          exact (i.property.2 (he.symm ▸ (ht (j,l)).1)).elim
      | succ k =>
        cases l with
        | zero =>
          change v (i,k) = j.val at he
          exact (j.property.2 (he ▸ (ht (i,k)).1)).elim
        | succ l =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hv he)
          rfl
    refine ⟨z,inj,fun _ => rfl,fun i k => (ht (i,k)).1,?_⟩
    intro i k
    obtain ⟨_,h₁,h₂⟩ := ht (i,k)
    have hr : rad i k ≤ δ (i,k) / 2 := by dsimp [rad]; gcongr; exact min_le_left _ _
    cases k with
    | zero => exact ⟨h₁.trans_le (by linarith [hδ (i,0)]),h₂.trans_le (by linarith [hδ (i,0)])⟩
    | succ k =>
      obtain ⟨_,h₃,h₄⟩ := ht (i,k)
      have hr' : rad i k ≤ δ (i,k+1) / 2 := by dsimp [rad]; gcongr; exact min_le_right _ _
      constructor
      · exact (abs_sub_le _ i.val _).trans_lt (by rw [abs_sub_comm i.val]; linarith)
      · exact (abs_sub_le _ (cdf ν i.val) _).trans_lt (by rw [abs_sub_comm (cdf ν i.val)]; linarith)
  have absorbChains {E : Type} (t : Set ℝ) (z : E × ℕ → ℝ)
      (hz : Function.Injective z) (hmem : ∀ i k, z (i,k) ∈ t)
      (advance : ℝ → ℝ) (hstep : ∀ i k, advance (z (i,k)) = z (i,k+1))
      (hfix : ∀ x ∉ Set.range z, advance x = x) :
      Set.BijOn advance t (t \ Set.range (fun i => z (i,0))) := by
    have hskip (i : E) (k : ℕ) : z (i,k+1) ∉ Set.range (fun j => z (j,0)) := by
      rintro ⟨j, hj⟩
      have := congrArg Prod.snd (hz hj)
      exact Nat.noConfusion this
    have hsub : Set.range (fun i => z (i,0)) ⊆ Set.range z :=
      by rintro _ ⟨i,rfl⟩; exact ⟨(i,0),rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      by_cases h : x ∈ Set.range z
      · obtain ⟨⟨i,k⟩,rfl⟩ := h
        rw [hstep]
        exact ⟨hmem _ _,hskip _ _⟩
      · rw [hfix x h]
        exact ⟨hx,fun hh => h (hsub hh)⟩
    · intro x _ y _ he
      by_cases hx : x ∈ Set.range z
      · obtain ⟨⟨i,k⟩,rfl⟩ := hx
        rw [hstep] at he
        by_cases hy : y ∈ Set.range z
        · obtain ⟨⟨j,l⟩,rfl⟩ := hy
          rw [hstep] at he
          have hij := hz he
          obtain ⟨rfl, hkl⟩ := Prod.mk.inj hij
          rw [Nat.succ.inj hkl]
        · rw [hfix y hy] at he
          exact (hy ⟨_, he⟩).elim
      · rw [hfix x hx] at he
        by_cases hy : y ∈ Set.range z
        · obtain ⟨⟨j,l⟩,rfl⟩ := hy
          rw [hstep] at he
          exact (hx ⟨_,he.symm⟩).elim
        · rwa [hfix y hy] at he
    · intro y hy
      by_cases h : y ∈ Set.range z
      · obtain ⟨⟨j,k⟩,rfl⟩ := h
        cases k with
        | zero => exact (hy.2 ⟨j,rfl⟩).elim
        | succ k => exact ⟨z (j,k),hmem _ _,hstep _ _⟩
      · exact ⟨y,hy.1,hfix y h⟩
  have sparseCorrection (ν : Measure ℝ) [NullSingletonClass ν]
      (e : ℝ → ℝ) (p r c : ℕ → ℝ)
      (hoff : ∀ x ∉ Set.range p, e x = 0)
      (hamp : ∀ n, |e (p n)| ≤ c n * r n)
      (hc : ∀ n, 0 ≤ c n) (hr : ∀ n, 0 ≤ r n)
      (hc0 : Filter.Tendsto c Filter.atTop (nhds 0))
      (hsum : (∑' n, ν (Metric.ball (p n) (r n))) ≠ ⊤) :
      ∀ᵐ x ∂ν, HasDerivAt e 0 x := by
    filter_upwards [(Set.countable_range p).ae_notMem ν, ae_eventually_notMem hsum]
      with x hx hballs
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hballs.and (hc0 (gt_mem_nhds hε)))
    have avoid : ∀ᶠ y in nhds x, ∀ n ∈ Finset.range N, y ≠ p n :=
      (Filter.eventually_all_finset _).2 fun n _ =>
        isOpen_ne.mem_nhds (fun eq => hx ⟨n, eq.symm⟩)
    filter_upwards [avoid] with y hy
    simp only [hoff x hx, smul_zero, sub_zero, Real.norm_eq_abs]
    by_cases h : y ∈ Set.range p
    · obtain ⟨n, rfl⟩ := h
      have hn : N ≤ n := by
        by_contra! hlt
        exact hy n (Finset.mem_range.mpr hlt) rfl
      obtain ⟨hout, hsmall⟩ := hN n hn
      have hdist : r n ≤ |p n - x| := by
        simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hout
      exact (hamp n).trans (mul_le_mul hsmall.le hdist (hr n) hε.le)
    · rw [hoff y h, abs_zero]
      positivity
  have correctionTolerance (E : Type) [Countable E] :
      ∃ δ : E → ℝ, (∀ i, 0 < δ i) ∧ ∀ (p : E → ℝ) (e : ℝ → ℝ),
        (∀ x ∉ Set.range p, e x = 0) → (∀ i, |e (p i)| ≤ δ i) →
        ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt e 0 x := by
    obtain ⟨idx,hidx⟩ := Countable.exists_injective_nat E
    let r (n : ℕ) : ℝ := (1/2 : ℝ)^n
    refine ⟨fun i => r (idx i) * r (idx i), fun i => by dsimp [r]; positivity, ?_⟩
    intro p e hoff hamp
    obtain ⟨w,hw⟩ := ((Set.countable_range p).ae_notMem (volume : Measure ℝ)).exists
    let v (n : ℕ) := if h : n ∈ Set.range idx then p h.choose else w
    have hv (i : E) : v (idx i) = p i := by
      have hi : idx i ∈ Set.range idx := ⟨i,rfl⟩
      simp only [v,dif_pos hi,hidx hi.choose_spec]
    apply sparseCorrection volume e v r r
    · intro x hx
      exact hoff x (by rintro ⟨i,rfl⟩; exact hx ⟨idx i,hv i⟩)
    · intro n
      by_cases h : n ∈ Set.range idx
      · obtain ⟨i,rfl⟩ := h
        rw [hv]
        exact hamp i
      · simp only [v,dif_neg h,hoff w hw,abs_zero]
        exact mul_self_nonneg _
    · intro n; dsimp [r]; positivity
    · intro n; dsimp [r]; positivity
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · simp only [Real.volume_ball]
      apply Summable.tsum_ofReal_ne_top
      exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left 2
  have repair (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      ∃ C H : ℝ → ℝ, Set.BijOn C ν.support (Set.Ioo 0 1) ∧
        Set.BijOn H (Set.Ioo 0 1) ν.support ∧
        Set.Countable {x | C x ≠ cdf ν x} ∧ Set.Countable {y | H y ≠ quantile ν y} ∧
        (∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt (fun t => C t - cdf ν t) 0 x) ∧
        (∀ᵐ y ∂(volume : Measure ℝ), HasDerivAt (fun t => H t - quantile ν t) 0 y) := by
    let I := Set.Ioo (0:ℝ) 1
    let G := quantile ν '' I
    let E := ν.support \ G
    obtain ⟨hG,hE,hF⟩ := quantileImage ν hac
    letI : Countable E := hE.to_subtype
    obtain ⟨δ,hδ,hsmall⟩ := correctionTolerance (E × ℕ)
    obtain ⟨z,hz,hzero,hsucc,hbound⟩ := smallChains ν hac δ hδ
    let next (p : E × ℕ) := z (p.1,p.2+1)
    let label (p : E × ℕ) := cdf ν (next p)
    let adv (x : ℝ) := if h : x ∈ Set.range z then next h.choose else x
    have step (i : E) (k : ℕ) : adv (z (i,k)) = next (i,k) := by
      have hi : z (i,k) ∈ Set.range z := ⟨_,rfl⟩
      simp only [adv,dif_pos hi,hz hi.choose_spec]
    have fix (x : ℝ) (hx : x ∉ Set.range z) : adv x = x := dif_neg hx
    have zmem (i : E) (k : ℕ) : z (i,k) ∈ ν.support := by
      cases k with
      | zero => rw [hzero]; exact i.property.1
      | succ k => exact hG (hsucc _ _)
    have hset : ν.support \ Set.range (fun i : E => z (i,0)) = G := by
      ext x
      simp only [hzero, Subtype.range_coe_subtype, Set.mem_sdiff, E]
      exact ⟨fun h => by by_contra hh; exact h.2 ⟨h.1,hh⟩,
        fun h => ⟨hG h,fun hn => hn.2 h⟩⟩
    have ha := absorbChains ν.support z hz zmem adv step fix
    rw [hset] at ha
    let C (x : ℝ) := cdf ν (adv x)
    have hb : Set.BijOn C ν.support I := hF.comp ha
    let H (y : ℝ) := if y ∈ I then Function.invFunOn C ν.support y else quantile ν y
    have heq : Set.EqOn H (Function.invFunOn C ν.support) I := fun y hy => if_pos hy
    have hH : Set.BijOn H I ν.support := (hb.symm hb.invOn_invFunOn.symm).congr heq.symm
    have hId (w : ℝ) (hw : w ∈ I) : cdf ν (quantile ν w) = w := by
      apply le_antisymm _ ((inv ν w _ hw).mp le_rfl)
      by_contra! h
      have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume := Measure.integrable_toReal_rnDeriv
      have hc : Continuous (cdf ν) := by
        rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
        exact continuous_const.add (hf.continuous_primitive 0)
      have hmore : ∀ᶠ t in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), w < cdf ν t :=
        nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt h)
      have hleft : ∀ᶠ t in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), t < quantile ν w := self_mem_nhdsWithin
      obtain ⟨t,ht,hv⟩ := (Filter.Eventually.and hleft hmore).exists
      exact ht.not_ge ((inv ν w t hw).mpr hv.le)
    have hQ (x : ℝ) (hx : x ∈ G) : quantile ν (cdf ν x) = x := by
      obtain ⟨y,hy,rfl⟩ := hx
      rw [hId y hy]
    have back (x : ℝ) (hx : x ∈ ν.support) : H (C x) = x := by
      rw [heq (hb.mapsTo hx)]
      exact hb.invOn_invFunOn.1 hx
    have forw (p : E × ℕ) : C (z p) = label p := by
      rcases p with ⟨i,k⟩
      exact congrArg (fun x => cdf ν x) (step i k)
    have backLabel (p : E × ℕ) : H (label p) = z p := by
      rw [← forw, back _ (zmem _ _)]
    have offC (x : ℝ) (hx : x ∉ Set.range z) : C x = cdf ν x := congrArg _ (fix x hx)
    have offH (y : ℝ) (hy : y ∉ Set.range label) : H y = quantile ν y := by
      by_cases hI : y ∈ I
      · obtain ⟨x,hx,he⟩ := hb.surjOn hI
        rw [← he,back _ hx]
        have hnot : x ∉ Set.range z := by
          rintro ⟨p,rfl⟩
          exact hy ⟨p,(forw p).symm.trans he⟩
        rw [offC x hnot]
        exact (hQ _ (fix x hnot ▸ ha.mapsTo hx)).symm
      · exact if_neg hI
    refine ⟨C,H,hb,hH,(Set.countable_range z).mono (fun x hx => by
      by_contra hh; exact hx (offC x hh)),(Set.countable_range label).mono (fun y hy => by
      by_contra hh; exact hy (offH y hh)),?_,?_⟩
    · apply hsmall z _ (fun x hx => sub_eq_zero.mpr (offC x hx))
      rintro ⟨i,k⟩
      rw [forw]
      exact (hbound i k).2.le
    · apply hsmall label _ (fun y hy => sub_eq_zero.mpr (offH y hy))
      rintro ⟨i,k⟩
      rw [backLabel, show quantile ν (label (i,k)) = next (i,k) from hQ _ (hsucc i k), abs_sub_comm]
      exact (hbound i k).1.le
  let U := volume.restrict (Set.Icc (0 : ℝ) 1)
  have pit (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      MeasurePreserving (cdf ν) ν U := by
    refine ⟨(monotone_cdf ν).measurable, ?_⟩
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply (monotone_cdf _).measurable measurableSet_Iic,
      show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, Measure.restrict_apply measurableSet_Iic]
    let F : ℝ → ℝ := cdf ν
    change ν (F ⁻¹' Set.Iic t) = _
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume :=
      Measure.integrable_toReal_rnDeriv
    have hc : Continuous F := by
      rw [show F = _ from funext (primitive ν hac)]
      exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0)
    have hm : Monotone F := monotone_cdf _
    rw [show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) by
      ext x
      simp [and_left_comm, and_comm, and_assoc], Real.volume_Icc, sub_zero]
    by_cases ht : 1 ≤ t
    · rw [min_eq_right ht, show F ⁻¹' Set.Iic t = Set.univ from
          Set.eq_univ_of_forall (fun x => (cdf_le_one _ x).trans ht)]
      simp
    rw [min_eq_left (le_of_not_ge ht)]
    let S := F ⁻¹' Set.Iic t
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt (lt_of_not_ge ht)).exists
    have hbd : BddAbove S := ⟨b, fun x hx => le_of_not_gt fun h =>
      (not_lt_of_ge (show F x ≤ t from hx)) (hb.trans_le (hm h.le))⟩
    rcases S.eq_empty_or_nonempty with he | hn
    · have hnpos : t ≤ 0 := by
        by_contra! hp
        obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const hp).exists
        have haS : a ∈ S := ha.le
        simpa [he] using haS
      change ν S = _
      simp [he, hnpos]
    have hmax : sSup S ∈ S := (isLUB_csSup hn hbd).mem_of_isClosed hn (isClosed_Iic.preimage hc)
    have hs : S = Set.Iic (sSup S) := Set.ext fun x =>
      ⟨fun hx => le_csSup hbd hx, fun hx => (hm hx).trans hmax⟩
    have heq : F (sSup S) = t := by
      apply le_antisymm hmax
      by_contra! h
      have hnhood := hc.continuousAt.eventually_lt_const h
      have hright : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), sSup S < x := self_mem_nhdsWithin
      have hevent : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), F x < t :=
        nhdsWithin_le_nhds hnhood
      obtain ⟨x, hlt, hx⟩ := (Filter.Eventually.and hright hevent).exists
      exact hlt.not_ge (le_csSup hbd (show x ∈ S from hx.le))
    change ν S = _
    rw [hs, ← ofReal_cdf, ← heq]
  have monoQ (ν : Measure ℝ) : Monotone (fun w : Set.Ioo (0 : ℝ) 1 => quantile ν w) := by
    intro w v hwv
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const w.property.1).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt v.property.2).exists
    apply csInf_le_csInf
    · exact ⟨a, fun x hx => le_of_not_gt fun h => ha.not_ge ((show (w : ℝ) ≤ cdf ν x from hx).trans ((monotone_cdf ν) h.le))⟩
    · exact ⟨b, hb.le⟩
    · exact fun x hx => (show (w : ℝ) ≤ v from hwv).trans hx
  have measurableQ (ν : Measure ℝ) : Measurable (quantile ν) := by
    apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo (monoQ ν).measurable
    let S := (Set.Ioo (0 : ℝ) 1)ᶜ
    have e : S.domRestrict (quantile ν) = fun x => if x.val ≤ 0 then sInf (Set.univ : Set ℝ)
        else if x.val = 1 then quantile ν 1 else sInf (∅ : Set ℝ) := by
      funext x
      change quantile ν x.val = _
      split_ifs with hl he
      · unfold quantile
        congr 1
        exact Set.eq_univ_of_forall fun t => hl.trans (cdf_nonneg ν t)
      · rw [he]
      · unfold quantile
        congr 1
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hv := x.property
        change ¬ (0 < x.val ∧ x.val < 1) at hv
        exact he (le_antisymm (ht.trans (cdf_le_one ν t)) (le_of_not_gt fun h => hv ⟨lt_of_not_ge hl,h⟩))
    rw [e]
    exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const) measurable_const measurable_const)
  have qlaw (ν : Measure ℝ) [IsProbabilityMeasure ν] : MeasurePreserving (quantile ν) U ν := by
    have interior : ∀ᵐ v ∂U, v ∈ Set.Ioo (0:ℝ) 1 := by
      rw [show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, ← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    haveI : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Icc]⟩
    have result : MeasurePreserving (quantile ν) U ν := by
      refine ⟨(measurableQ ν), Measure.ext_of_Iic _ _ fun x => ?_⟩
      rw [Measure.map_apply (measurableQ ν) measurableSet_Iic]
      have heq : (quantile ν) ⁻¹' Set.Iic x =ᵐ[U] Set.Iic (cdf ν x) := by
        filter_upwards [interior] with v hv using propext (inv ν v x hv)
      rw [measure_congr heq, show U = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl, Measure.restrict_apply measurableSet_Iic]
      have he : Set.Iic (cdf ν x) ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 (cdf ν x) := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        constructor <;> intro h <;> grind [cdf_le_one ν x]
      rw [he, Real.volume_Icc, sub_zero, ofReal_cdf]
    exact result
  have goodF (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      ∀ᵐ x ∂ν, ∃ r : ℝ, HasDerivAt (cdf ν) r x ∧ r ≠ 0 := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume := Measure.integrable_toReal_rnDeriv
    filter_upwards [hac.ae_le (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable),
      hac.ae_le (Measure.rnDeriv_lt_top ν volume), Measure.rnDeriv_pos hac] with x hx hfin hp
    refine ⟨_, ?_, (ENNReal.toReal_pos hp.ne' hfin.ne).ne'⟩
    rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
    exact (hx 0).const_add _
  have goodQ (ν : Measure ℝ) [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
      ∀ᵐ w ∂U, ∃ s : ℝ, HasDerivAt (quantile ν) s w ∧ s ≠ 0 := by
    have hf : Integrable (fun t => (ν.rnDeriv volume t).toReal) volume := Measure.integrable_toReal_rnDeriv
    have hc : Continuous (cdf ν) := by
      rw [show ⇑(cdf ν) = _ from funext (primitive ν hac)]
      exact continuous_const.add (hf.continuous_primitive 0)
    have identity (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) : cdf ν (quantile ν w) = w := by
      apply le_antisymm _ ((inv ν w _ hw).mp le_rfl)
      by_contra! h
      have hleft : ∀ᶠ x in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), x < quantile ν w := self_mem_nhdsWithin
      have hmore : ∀ᶠ x in nhdsWithin (quantile ν w) (Set.Iio (quantile ν w)), w < cdf ν x :=
        nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt h)
      obtain ⟨x,hx,hv⟩ := (Filter.Eventually.and hleft hmore).exists
      exact hx.not_ge ((inv ν w x hw).mpr hv.le)
    have mon : MonotoneOn (quantile ν) (Set.Ioo (0 : ℝ) 1) :=
      fun a ha b hb hab => monoQ ν (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) hab
    have hU : U = volume.restrict (Set.Ioo (0 : ℝ) 1) := restrict_Ioo_eq_restrict_Icc.symm
    have hF := (qlaw ν).quasiMeasurePreserving.ae (goodF ν hac)
    rw [hU] at hF ⊢
    filter_upwards [mon.ae_differentiableWithinAt measurableSet_Ioo, hF,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with w hw hfw hmem
    obtain ⟨r,hr,_⟩ := hfw
    have hq := (hw.differentiableAt (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    refine ⟨_,hq,?_⟩
    have eq : (cdf ν ∘ quantile ν) =ᶠ[nhds w] id :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun z hz => identity z hz
    have e := (hr.comp w hq).deriv.symm.trans eq.deriv_eq
    rw [deriv_id] at e
    intro h
    simp [h] at e
  let Good (ν : Measure ℝ) (g : ℝ → ℝ) := ∀ᵐ x ∂ν, ∃ r : ℝ, HasDerivAt g r x ∧ r ≠ 0
  have modified {ν ρ : Measure ℝ} [NullSingletonClass ν] {f g : ℝ → ℝ}
      (hm : MeasurePreserving f ν ρ) (hdif : Good ν f)
      (hc : Set.Countable {x | g x ≠ f x})
      (he : ∀ᵐ x ∂ν, HasDerivAt (fun t => g t - f t) 0 x) :
      MeasurePreserving g ν ρ ∧ Good ν g := by
    constructor
    · refine ⟨hm.measurable.measurable_of_countable_ne (by simpa only [ne_comm] using hc), ?_⟩
      apply Eq.trans (Measure.map_congr _) hm.map_eq
      filter_upwards [hc.ae_notMem ν] with x hx using not_not.mp hx
    · filter_upwards [hdif,he] with x hx hx'
      obtain ⟨r,hr,hr0⟩ := hx
      refine ⟨r,?_,hr0⟩
      simpa using hx'.fun_add hr
  have transport (ν ρ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
      (hν : ν ≪ volume) (hρ : ρ ≪ volume) :
      ∃ g : ℝ → ℝ, Set.BijOn g ν.support ρ.support ∧ MeasurePreserving g ν ρ ∧ Good ν g := by
    obtain ⟨C,_,hb,_,hc,_,he,_⟩ := repair ν hν
    obtain ⟨_,H,_,hb',_,hc',_,he'⟩ := repair ρ hρ
    letI : NullSingletonClass ν := ⟨fun x => hν (measure_singleton x)⟩
    letI : NullSingletonClass U := inferInstanceAs (NullSingletonClass (volume.restrict (Set.Icc (0:ℝ) 1)))
    obtain ⟨mc,dc⟩ := modified (pit ν hν) (goodF ν hν) hc (hν.ae_le he)
    obtain ⟨mh,dh⟩ := modified (qlaw ρ) (goodQ ρ hρ) hc' (ae_restrict_of_ae he')
    refine ⟨H ∘ C,hb'.comp hb,mh.comp mc,?_⟩
    filter_upwards [dc,mc.quasiMeasurePreserving.ae dh] with x hx hy
    obtain ⟨r,hr,hr0⟩ := hx
    obtain ⟨t,ht,ht0⟩ := hy
    exact ⟨_,ht.comp x hr,mul_ne_zero ht0 hr0⟩
  let A := householderMat d (α 0)
  obtain ⟨_, hA, hA0⟩ := matrices.1 _ (hi 0)
  have rotation :
      (stdGaussian d).map (fun x => A.mulVec x) = stdGaussian d := by
    set G := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) with hG
    have hP : stdGaussian d = G.map (WithLp.ofLp) := by
      rw [hG, ← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := by
        funext x; rfl
      rw [this, Measure.map_id]
      rfl
    have hu : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A ∈
        unitary (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) hA
    set f := Unitary.linearIsometryEquiv ⟨_, hu⟩ with hf
    have hfx : ∀ x, WithLp.ofLp (f x) = A.mulVec (WithLp.ofLp x) := fun x => rfl
    have hcomp : (fun x => A.mulVec x) ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) =
        WithLp.ofLp ∘ f := by
      funext x; simp only [Function.comp_apply, hfx]
    rw [hP, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) f.continuous.measurable, ProbabilityTheory.stdGaussian_map]
  let γ := gaussianReal 0 1
  have hgac : γ ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hγ : γ.support = Set.univ := by
    have hh := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).support_mono
    simpa [Measure.support_eq_univ (μ := (volume : Measure ℝ))] using Set.eq_univ_of_univ_subset
      (by simpa only [Measure.support_eq_univ (μ := (volume : Measure ℝ))] using hh :
        Set.univ ⊆ γ.support)
  choose g gb gm gd using fun i => transport (μ i) γ (hμ i).2 hgac
  choose h hb hm hd' using fun i => transport γ (μ i) hgac (hμ i).2
  let coord (v : Fin d → ℝ → ℝ) (x : Fin d → ℝ) := fun i => v i (x i)
  let f := coord h ∘ A.mulVec ∘ coord g
  have toG : MeasurePreserving (coord g) P (stdGaussian d) :=
    measurePreserving_pi μ (fun _ => γ) gm
  have back : MeasurePreserving (coord h) (stdGaussian d) P :=
    measurePreserving_pi (fun _ => γ) μ hm
  have rot : MeasurePreserving A.mulVec (stdGaussian d) (stdGaussian d) := ⟨by fun_prop, rotation⟩
  have mf : MeasurePreserving f P P := back.comp (rot.comp toG)
  have memS (x : Fin d → ℝ) : x ∈ S ↔ ∀ i, x i ∈ (μ i).support := by
    constructor
    · intro hx i
      apply (Measure.mem_support_iff_forall _).mpr
      intro V hV
      obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
      have hp := (Measure.mem_support_iff_forall _).mp hx _ (Metric.ball_mem_nhds x hr)
      change 0 < Measure.pi μ (Metric.ball x r) at hp
      rw [Measure.pi_ball μ x hr] at hp
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ _))) (measure_mono hrV)
    · intro hx
      apply (Measure.mem_support_iff_forall _).mpr
      intro V hV
      obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
      apply lt_of_lt_of_le _ (measure_mono hrV)
      change 0 < Measure.pi μ (Metric.ball x r)
      rw [Measure.pi_ball μ x hr]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        ((Measure.mem_support_iff_forall _).mp (hx i) _ (Metric.ball_mem_nhds _ hr)).ne')
  have coordBij (v : Fin d → ℝ → ℝ) (X Y : Set (Fin d → ℝ)) (s t : Fin d → Set ℝ)
      (hs : ∀ x, x ∈ X ↔ ∀ i, x i ∈ s i) (ht : ∀ x, x ∈ Y ↔ ∀ i, x i ∈ t i)
      (hv : ∀ i, Set.BijOn (v i) (s i) (t i)) : Set.BijOn (coord v) X Y := by
    refine ⟨fun x hx => (ht _).mpr fun i => (hv i).mapsTo ((hs x).mp hx i),?_,?_⟩
    · intro x hx y hy he
      exact funext fun i => (hv i).injOn ((hs x).mp hx i) ((hs y).mp hy i) (congrFun he i)
    · intro y hy
      choose x hx hvx using fun i => (hv i).surjOn ((ht y).mp hy i)
      exact ⟨x,(hs x).mpr hx,funext hvx⟩
  have univG (x : Fin d → ℝ) : x ∈ Set.univ ↔ ∀ i, x i ∈ γ.support := by simp [hγ]
  have biG := coordBij g S Set.univ _ _ memS univG gb
  have biH := coordBij h Set.univ S _ _ univG memS hb
  have biA : Set.BijOn A.mulVec Set.univ Set.univ := by
    rw [Set.bijOn_univ]
    have leftEq : A.transpose * A = 1 := by
      simpa only [Matrix.mem_orthogonalGroup_iff'] using hA
    have rightEq : A * A.transpose = 1 := by
      simpa only [Matrix.mem_orthogonalGroup_iff] using hA
    have hl : Function.LeftInverse A.transpose.mulVec A.mulVec := fun x => by
      rw [Matrix.mulVec_mulVec, leftEq, Matrix.one_mulVec]
    have hr : Function.RightInverse A.transpose.mulVec A.mulVec := fun x => by
      rw [Matrix.mulVec_mulVec, rightEq, Matrix.one_mulVec]
    exact ⟨hl.injective,hr.surjective⟩
  refine ⟨f,mf.measurable,biH.comp (biA.comp biG),?_,?_⟩
  · intro i j
    have row (u : Fin d → ℝ) {r : ℝ} (hr : HasDerivAt (g j) r (u j)) :
        HasDerivAt (fun t => A.mulVec (coord g (Function.update u j t)) i)
          (A i j * r) (u j) := by
      let a (k : Fin d) := if k = j then A i j * r else 0
      have hk (k : Fin d) : HasDerivAt (fun t => A i k * g k (Function.update u j t k)) (a k) (u j) := by
        by_cases h : k = j
        · subst k
          simpa [a] using hr.const_mul (A i j)
        · simp only [Function.update_of_ne h, a, if_neg h]
          exact hasDerivAt_const _ _
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
      simpa [a, Matrix.mulVec, dotProduct, coord] using h
    have pre := (measurePreserving_eval μ j).quasiMeasurePreserving.ae (gd j)
    have post := ((measurePreserving_eval (fun _ : Fin d => γ) i).comp
      (rot.comp toG)).quasiMeasurePreserving.ae (hd' i)
    filter_upwards [pre,post,(Measure.support_mem_ae (μ := P))] with u hu hv hus
    obtain ⟨r,hr,hr0⟩ := hu
    obtain ⟨s,hs,hs0⟩ := hv
    have hs' : HasDerivAt (h i) s (A.mulVec (coord g (Function.update u j (u j))) i) := by
      simpa using hs
    have du := (hs'.comp (u j) (row u hr)).hasDerivWithinAt
      (s := {t | Function.update u j t ∈ S})
    apply du.derivWithin _ |>.trans_ne (mul_ne_zero hs0 (mul_ne_zero (hA0 i j) hr0))
    apply AccPt.uniqueDiffWithinAt
    rw [accPt_iff_nhds]
    intro V hV
    letI : NullSingletonClass (μ j) := ⟨fun x => (hμ j).2 (measure_singleton x)⟩
    have hp := (Measure.mem_support_iff_forall _).mp ((memS u).mp hus j) V hV
    obtain ⟨y,hy,hyS,hne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (p := fun y => y ∈ (μ j).support ∧ y ≠ u j) hp.ne'
      (ae_restrict_of_ae ((show ∀ᵐ y ∂(μ j), y ∈ (μ j).support from Measure.support_mem_ae).and ((μ j).ae_ne (u j))))
    refine ⟨y,⟨hy,(memS _).mpr ?_⟩,hne⟩
    intro l
    by_cases eq : l = j
    · subst l; simpa using hyS
    · simpa [Function.update_of_ne eq] using (memS u).mp hus l
  · intro u _
    exact (congrArg (fun ν : Measure (Fin d → ℝ) => ν (Set.Iic u)) mf.map_eq).symm.trans
      (Measure.map_apply mf.measurable measurableSet_Iic)

end DisentanglementImpossibility
