-- Prove2me | solution 1 for ConformalOutlierTesting.fpr_beta_distribution
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:49:08.71914+00:00
-- url     : https://prove2.me/submissions/ebb53073-6293-4d2c-ad14-6885997b1aef

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (α : ℝ) (hα1 : α < 1) (hl : 1 ≤ ⌊((n : ℝ) + 1) * α⌋₊) :
    (Measure.pi fun _ : Fin n => μ).map (fun s => fpr μ s α) =
      betaMeasure (⌊((n : ℝ) + 1) * α⌋₊ : ℝ) ((n : ℝ) + 1 - ⌊((n : ℝ) + 1) * α⌋₊) := by
  classical
  let l := ⌊((n : ℝ) + 1) * α⌋₊
  have ha : 0 ≤ ((n : ℝ) + 1) * α := by
    by_contra! hh
    simp [Nat.floor_of_nonpos hh.le] at hl
  have hln : l ≤ n := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt ha).2
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hα1 (by positivity : 0 < (n : ℝ) + 1)]
  have cut (s : Fin n → ℝ) (x : ℝ) :
      margPval s x ≤ α ↔ (Finset.univ.filter fun j => s j ≤ x).card < l := by
    unfold margPval
    rw [div_le_iff₀ (by positivity)]
    change _ ↔ _ < ⌊_⌋₊
    rw [← Nat.succ_le_iff, Nat.le_floor_iff (by
      by_contra! hh
      simp [Nat.floor_of_nonpos hh.le] at hl)]
    push_cast
    constructor <;> intro h <;> linarith
  let k : Fin n := ⟨l-1, by omega⟩
  have index : k.val + 1 = l := by dsimp [k]; omega
  have interval (s : Fin n → ℝ) :
      {x | margPval s x ≤ α} = Iio (orderStat s k) := by
    ext x
    change margPval s x ≤ α ↔ x < orderStat s k
    rw [cut]
    constructor
    · intro hx
      by_contra! h
      have sub : (Finset.Iic k).map (Tuple.sort s).toEmbedding ⊆
          Finset.univ.filter fun i => s i ≤ x := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Tuple.monotone_sort s)
          (Finset.mem_Iic.mp hi)).trans h⟩
      have hc := Finset.card_le_card sub
      rw [Finset.card_map, Fin.card_Iic, index] at hc
      omega
    · intro hx
      have sub : (Finset.univ.filter fun i => s i ≤ x) ⊆
          (Finset.Iio k).map (Tuple.sort s).toEmbedding := by
        intro j hj
        let i := (Tuple.sort s).symm j
        have he : Tuple.sort s i = j := Equiv.apply_symm_apply _ _
        refine Finset.mem_map.mpr ⟨i, Finset.mem_Iio.mpr ?_, he⟩
        by_contra! h
        have hm := Tuple.monotone_sort s h
        change orderStat s k ≤ s (Tuple.sort s i) at hm
        rw [he] at hm
        exact hx.not_ge (hm.trans (Finset.mem_filter.mp hj).2)
      have hc := Finset.card_le_card sub
      rw [Finset.card_map, Fin.card_Iio] at hc
      omega
  have fpr_eq (s : Fin n → ℝ) : fpr μ s α = cdf μ (orderStat s k) := by
    rw [fpr, interval, cdf_eq_real, Measure.real, measure_congr Iio_ae_eq_Iic]
  have sortMeas (d : ℕ) : Measurable (@orderStat d) := by
    intro B hB
    let A (σ : Equiv.Perm (Fin d)) := {x : Fin d → ℝ | Monotone (x ∘ σ) ∧ x ∘ σ ∈ B}
    have hm (σ : Equiv.Perm (Fin d)) : MeasurableSet (A σ) := by
      apply MeasurableSet.inter _ (hB.preimage (by fun_prop : Measurable (fun x : Fin d → ℝ => x ∘ σ)))
      change MeasurableSet {x : Fin d → ℝ | ∀ a b, a ≤ b → x (σ a) ≤ x (σ b)}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    convert MeasurableSet.iUnion hm using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun hx => ⟨Tuple.sort x, Tuple.monotone_sort x, hx⟩,
      fun ⟨σ,hm,hx⟩ => by
        change x ∘ Tuple.sort x ∈ B
        rwa [← Tuple.comp_sort_eq_comp_iff_monotone.mpr hm]⟩
  have m_orderStat : Measurable (fun s : Fin n → ℝ => orderStat s k) :=
    (measurable_pi_apply k).comp (sortMeas n)
  have m_fpr : Measurable (fun (s : Fin n → ℝ) => fpr μ s α) := by
    have h : (fun s : Fin n → ℝ => fpr μ s α) = (fun s => cdf μ (orderStat s k)) := funext fpr_eq
    rw [h]
    exact (monotone_cdf μ).measurable.comp m_orderStat
  let q (v : ℝ) := if v ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | v ≤ cdf μ x} else 0
  have inv (v x : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : q v ≤ x ↔ v ≤ cdf μ x := by
    let S := {y : ℝ | v ≤ cdf μ y}
    obtain ⟨lo,hlo⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hv.1)).exists
    obtain ⟨hi,hhi⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hv.2)).exists
    have hne : S.Nonempty := ⟨hi, hhi.le⟩
    have hbdd : BddBelow S := ⟨lo, fun y hy => by
      by_contra! hh
      exact (not_le_of_gt hlo) (hy.trans ((monotone_cdf μ) hh.le))⟩
    have hlim : v ≤ cdf μ (sInf S) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds
        (((cdf μ).right_continuous (sInf S)).mono Ioi_subset_Ici_self : ContinuousWithinAt _ _ _)
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨z,hz,hzy⟩ := (csInf_lt_iff hbdd hne).mp (show sInf S < y from hy)
      exact hz.trans ((monotone_cdf μ) hzy.le)
    simp only [q, if_pos hv]
    exact ⟨fun h => hlim.trans ((monotone_cdf μ) h), fun h => csInf_le hbdd (show x ∈ S from h)⟩
  have qm : Measurable q := by
    apply measurable_of_Iic
    intro x
    have eq : q ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf μ x)) ∪
        (if (0:ℝ) ≤ x then (Ioo 0 1)ᶜ else ∅) := by
      ext v
      by_cases hv : v ∈ Ioo (0:ℝ) 1
      · by_cases hx : 0 ≤ x <;> simp [hx, hv, inv v x hv, Set.mem_preimage, Set.mem_Iic]
      · have hq : q v = 0 := by simp only [q, if_neg hv]
        by_cases hx : 0 ≤ x <;> simp [hq, hx, hv, Set.mem_preimage]
    rw [eq]
    split <;> measurability
  have interior : ∀ᵐ v ∂unifLaw, v ∈ Ioo (0:ℝ) 1 := by
    rw [unifLaw, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  haveI : IsProbabilityMeasure unifLaw := ⟨by simp [unifLaw, Real.volume_Icc]⟩
  have qpres : MeasurePreserving q unifLaw μ := by
    refine ⟨qm, Measure.ext_of_Iic _ _ fun x => ?_⟩
    rw [Measure.map_apply qm measurableSet_Iic]
    have heq : q ⁻¹' Iic x =ᵐ[unifLaw] Iic (cdf μ x) := by
      filter_upwards [interior] with v hv using propext (inv v x hv)
    rw [measure_congr heq, unifLaw, Measure.restrict_apply measurableSet_Iic]
    have he : Iic (cdf μ x) ∩ Icc (0:ℝ) 1 = Icc 0 (cdf μ x) := by
      ext v
      simp only [Set.mem_inter_iff, mem_Iic, mem_Icc]
      constructor <;> intro h <;> grind [cdf_le_one μ x]
    rw [he, Real.volume_Icc, sub_zero, ofReal_cdf]

  have rightInv (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : cdf μ (q v) = v := by
    apply le_antisymm _ ((inv v _ hv).mp le_rfl)
    have jump := (cdf μ).measure_singleton (q v)
    rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at jump
    apply jump.trans
    apply le_of_tendsto ((monotone_cdf μ).tendsto_leftLim _)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_of_lt (lt_of_not_ge (fun h => (not_le_of_gt hy) ((inv v y hv).mpr h)))
  have pit : MeasurePreserving (cdf μ) μ unifLaw := by
    refine ⟨(monotone_cdf μ).measurable, ?_⟩
    calc
      _ = (unifLaw.map q).map (cdf μ) := congrArg (Measure.map (cdf μ)) qpres.map_eq.symm
      _ = unifLaw.map ((cdf μ) ∘ q) := Measure.map_map (monotone_cdf μ).measurable qm
      _ = Measure.map id unifLaw := Measure.map_congr (interior.mono fun v hv => rightInv v hv)
      _ = _ := Measure.map_id
  have transSort (s : Fin n → ℝ) :
      cdf μ (orderStat s k) = orderStat (fun i => cdf μ (s i)) k := by
    have hm := (monotone_cdf μ).comp (Tuple.monotone_sort s)
    exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr (show Monotone ((fun i => cdf μ (s i)) ∘ Tuple.sort s) from hm)) k
  have pp := measurePreserving_pi (fun _ : Fin n => μ) (fun _ => unifLaw) (fun _ => pit)
  rw [show (fun s => fpr μ s α) = (fun s => orderStat s k) ∘ (fun s i => cdf μ (s i)) from
    funext fun s => (fpr_eq s).trans (transSort s), ← Measure.map_map m_orderStat pp.measurable,
    pp.map_eq]
  let P := Measure.pi fun _ : Fin n => unifLaw
  let D (x : ℝ) (s : Fin n → ℝ) := Finset.univ.filter fun i => s i ≤ x
  have fiber (x : ℝ) (a : Finset (Fin n)) :
      D x ⁻¹' {a} = Set.univ.pi (fun i => if i ∈ a then Iic x else (Iic x)ᶜ) := by
    ext s
    change D x s = a ↔ _
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    rw [Finset.ext_iff]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      by_cases hi : i ∈ a <;> simp [hi, h i] <;> exact lt_of_not_ge (fun hh => hi ((h i).mp hh))
    · intro h i
      specialize h i
      by_cases hi : i ∈ a <;> simpa [hi] using h
  have fm (x : ℝ) (a : Finset (Fin n)) : MeasurableSet (D x ⁻¹' {a}) := by
    rw [fiber]
    apply MeasurableSet.pi Set.countable_univ
    intro i _
    split <;> measurability
  have point (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (a : Finset (Fin n)) :
      P.real (D x ⁻¹' {a}) = x ^ a.card * (1-x) ^ (n-a.card) := by
    have hu : unifLaw.real (Iic x) = x := by
      rw [measureReal_def, unifLaw, Measure.restrict_apply measurableSet_Iic,
        show Iic x ∩ Icc 0 1 = Icc 0 x by ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]
    dsimp only [P]
    rw [fiber, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [apply_ite, ← measureReal_def, hu, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [Finset.prod_ite]
    simp [Finset.filter_not, Finset.card_sdiff, hu]
  have mass (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (j : ℕ) :
      P.real {s | (D x s).card = j} = n.choose j * x^j * (1-x)^(n-j) := by
    let A : Finset (Finset (Fin n)) := Finset.univ.powersetCard j
    have he : {s | (D x s).card = j} = D x ⁻¹' (↑A : Set _) := by
      ext s
      simp [A]
    rw [he, ← sum_measureReal_preimage_singleton A (fun a _ => fm x a)]
    calc
      _ = ∑ a ∈ A, x^j * (1-x)^(n-j) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [point x hx, (Finset.mem_powersetCard.mp ha).2]
      _ = _ := by simp [A, mul_assoc]
  let tailPolynomial (n k : ℕ) : Polynomial ℝ :=
    1 - ∑ i ∈ Finset.range (k+1), bernsteinPolynomial ℝ n i
  
  have tail_derivative (r k : ℕ) :
      (tailPolynomial r k).derivative = (r : Polynomial ℝ) * bernsteinPolynomial ℝ (r-1) k := by
    induction k with
    | zero => simp [tailPolynomial, bernsteinPolynomial.derivative_zero]
    | succ k ih =>
      have e : tailPolynomial r (k+1) = tailPolynomial r k - bernsteinPolynomial ℝ r (k+1) := by
        simp [tailPolynomial, Finset.sum_range_succ]; ring
      rw [e, Polynomial.derivative_sub, ih, bernsteinPolynomial.derivative_succ]
      ring
  
  have density (k b : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
      betaPDFReal ((k:ℝ)+1) ((b:ℝ)+1) x =
        (((k+b+1:ℕ):ℝ) * (bernsteinPolynomial ℝ (k+b) k).eval x) := by
    have comb := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k b)
    rw [Nat.add_sub_cancel_left] at comb
    have hc : (((k+b).choose k : ℕ):ℝ) * (k.factorial:ℝ) * (b.factorial:ℝ) = ((k+b).factorial:ℝ) := by
      exact_mod_cast comb
    rw [betaPDFReal, if_pos (show 0 < x ∧ x < 1 from hx), beta, show (k:ℝ)+1+(b+1) = ((k+b+1:ℕ):ℝ)+1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial]
    simp only [add_sub_cancel_right, Real.rpow_natCast, bernsteinPolynomial, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.add_sub_cancel_left,Nat.factorial_succ,Nat.cast_mul]
    field_simp
    rw [← hc]
    ring
  
  have integral_beta (k b : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) :
      (∫ x in (0:ℝ)..p, betaPDFReal ((k:ℝ)+1) ((b:ℝ)+1) x) =
        (tailPolynomial (k+b+1) k).eval p := by
    let n := k+b+1
    have d (x : ℝ) : HasDerivAt (fun y => (tailPolynomial n k).eval y)
        ((n:ℝ) * (bernsteinPolynomial ℝ (k+b) k).eval x) x := by
      simpa [tail_derivative,n] using (tailPolynomial n k).hasDerivAt x
    have hz : (tailPolynomial n k).eval 0 = 0 := by
      simp [tailPolynomial, Polynomial.eval_finsetSum, bernsteinPolynomial.eval_at_0]
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=p)
      (fun x _ => d x) ((continuous_const.mul (bernsteinPolynomial ℝ (k+b) k).continuous).intervalIntegrable ..)
    rw [hz,sub_zero] at hEq
    rw [← hEq]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hp.1]
    intro x hx
    exact density k b ⟨hx.1,hx.2.trans_le hp.2⟩
  let L := P.map (fun s => orderStat s k)
  haveI : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map m_orderStat.aemeasurable
  have cL (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      cdf L x = (tailPolynomial n k.val).eval x := by
    dsimp only [L]
    rw [cdf_eq_real, map_measureReal_apply m_orderStat measurableSet_Iic]
    let count (s : Fin n → ℝ) := (D x s).card
    have fibers (j : ℕ) : MeasurableSet (count ⁻¹' {j}) := by
      have he : count ⁻¹' {j} = ⋃ a ∈ (Finset.univ.powersetCard j : Finset (Finset (Fin n))), D x ⁻¹' {a} := by
        ext s
        simp [count]
      rw [he]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ => fm x a
    have he : (fun s => orderStat s k) ⁻¹' Iic x =
        (count ⁻¹' (↑(Finset.range (k.val+1)) : Set ℕ))ᶜ := by
      ext s
      have h := Set.ext_iff.mp (interval s) x
      change (margPval s x ≤ α ↔ x < orderStat s k) at h
      rw [cut] at h
      simpa [count, D, index, not_lt] using not_congr h.symm
    rw [he, probReal_compl_eq_one_sub (by
      rw [← Set.biUnion_preimage_singleton]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => fibers j),
      ← sum_measureReal_preimage_singleton _ (fun j _ => fibers j)]
    simp only [tailPolynomial, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show count ⁻¹' {j} = {s | (D x s).card = j} by ext s; simp [count]]
    simpa [bernsteinPolynomial] using mass x hx j
  let b := n-l
  have nn : k.val+b+1 = n := by dsimp [b]; omega
  let R := betaMeasure ((k.val:ℝ)+1) ((b:ℝ)+1)
  haveI : IsProbabilityMeasure R := isProbabilityMeasureBeta (by positivity) (by positivity)
  have cR (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      cdf R x = (tailPolynomial n k.val).eval x := by
    have ii := integral_beta k.val b hx
    rw [nn] at ii
    rw [← ii, intervalIntegral.integral_of_le hx.1, cdf_eq_real]
    have nonneg (y : ℝ) : 0 ≤ betaPDFReal ((k.val:ℝ)+1) ((b:ℝ)+1) y := by
      by_cases h : y ∈ Ioo (0:ℝ) 1
      · exact (betaPDFReal_pos h.1 h.2 (by positivity) (by positivity)).le
      · simp [betaPDFReal, show ¬ (0 < y ∧ y < 1) from h]
    dsimp only [R]
    rw [measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic,
      ← Iic_union_Ioc_eq_Iic hx.1, lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc (a := (0:ℝ)) (c := x) le_rfl),
      setLIntegral_eq_zero measurableSet_Iic (fun y hy => betaPDF_eq_zero_of_nonpos hy), zero_add]
    symm
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall nonneg)
      (measurable_betaPDFReal ..).aestronglyMeasurable
  have zeroT : (tailPolynomial n k.val).eval 0 = 0 := by
    simp [tailPolynomial, Polynomial.eval_finsetSum, bernsteinPolynomial.eval_at_0]
  have oneT : (tailPolynomial n k.val).eval 1 = 1 := by
    simp [tailPolynomial, Polynomial.eval_finsetSum, bernsteinPolynomial.eval_at_1,
      Finset.sum_ite_eq', show ¬ n < k.val+1 by have := k.isLt; omega]
  have same : L = R := by
    apply Measure.eq_of_cdf
    ext x
    by_cases h0 : 0 ≤ x
    · by_cases h1 : x ≤ 1
      · exact (cL x ⟨h0,h1⟩).trans (cR x ⟨h0,h1⟩).symm
      · have h := (monotone_cdf L) (le_of_not_ge h1)
        have h' := (monotone_cdf R) (le_of_not_ge h1)
        rw [cL 1 (by constructor <;> norm_num), oneT] at h
        rw [cR 1 (by constructor <;> norm_num), oneT] at h'
        linarith [cdf_le_one L x, cdf_le_one R x]
    · have h := (monotone_cdf L) (le_of_not_ge h0)
      have h' := (monotone_cdf R) (le_of_not_ge h0)
      rw [cL 0 (by constructor <;> norm_num), zeroT] at h
      rw [cR 0 (by constructor <;> norm_num), zeroT] at h'
      linarith [cdf_nonneg L x, cdf_nonneg R x]
  change L = betaMeasure (l:ℝ) ((n:ℝ)+1-l)
  have e : (k.val:ℝ)+1 = l := by exact_mod_cast index
  have eb : (b:ℝ)+1 = (n:ℝ)+1-l := by dsimp [b]; rw [Nat.cast_sub hln]; ring
  simpa only [R, e, eb] using same

end ConformalOutlierTesting
