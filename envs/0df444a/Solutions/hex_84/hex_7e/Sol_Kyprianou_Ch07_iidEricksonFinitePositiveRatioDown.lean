-- Prove2me | solution 1 for Kyprianou.Ch07.iidEricksonFinitePositiveRatioDown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:51:02.270146+00:00
-- url     : https://prove2.me/submissions/da5ec462-dccd-4c79-82fc-e7895f5ed57f

import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Theorems.hex_8b.hex_b7.Thm_Kyprianou_Ch07_Bridges_iidNegativePartRenewalAndSignedPairLaw
import Theorems.hex_3d.hex_7b.Thm_Kyprianou_Ch07_Bridges_iidFiniteRatioCrossingProbabilitySummable
import Theorems.hex_3f.hex_70.Thm_Kyprianou_Ch07_Bridges_iidNonnegativeInfiniteMeanStrongLaw
import Theorems.hex_cb.hex_53.Thm_Kyprianou_Ch07_Bridges_kestenIndependentPositiveNegativeDomination
import Theorems.hex_77.hex_f7.Thm_Kyprianou_Ch07_Bridges_independentProductSequencePairLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped ENNReal BigOperators Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem resample_pos_law (F : Measure Real) [IsProbabilityMeasure F]
    (hp : F (Ioi (0:Real)) ≠ 0) :
    let A := Ioi (0:Real)
    let q := F A
    let G := q⁻¹ • F.restrict A
    IsProbabilityMeasure G ∧
      (F.prod G).map (fun p : Real × Real => if 0 < p.1 then p.2 else p.1) = F := by
  classical
  let A := Ioi (0:Real)
  let q := F A
  let G := q⁻¹ • F.restrict A
  let f (p : Real × Real) := if 0 < p.1 then p.2 else p.1
  have hA : MeasurableSet A := measurableSet_Ioi
  have hq : q ≠ ⊤ := measure_ne_top _ _
  have hG (B : Set Real) (hB : MeasurableSet B) : G B = q⁻¹ * F (B ∩ A) := by
    simp [G, Measure.smul_apply, Measure.restrict_apply hB]
  letI : IsProbabilityMeasure G := ⟨by rw [hG _ MeasurableSet.univ,univ_inter]; exact ENNReal.inv_mul_cancel hp hq⟩
  refine ⟨inferInstance, Measure.ext fun B hB => ?_⟩
  have hf : Measurable f :=
    measurable_snd.ite (measurableSet_lt measurable_const measurable_fst) measurable_fst
  have he : f ⁻¹' B = (A ×ˢ B) ∪ ((B \ A) ×ˢ (univ : Set Real)) := by
    ext p
    by_cases h : 0<p.1 <;> simp [f,A,h]
  have hd : Disjoint (A ×ˢ B) ((B \ A) ×ˢ (univ : Set Real)) := by
    rw [Set.disjoint_left]
    rintro p ⟨hpA,_⟩ ⟨hpBA,_⟩
    exact hpBA.2 hpA
  rw [Measure.map_apply hf hB,he,measure_union hd ((hB.diff hA).prod MeasurableSet.univ),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
    hG B hB, ← mul_assoc, ENNReal.mul_inv_cancel hp hq, one_mul]
  exact measure_inter_add_sdiff B hA

private theorem crossing_product_upper {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (S H : Omega → Real) (W : Xi → Real)
    (hS : Measurable S) (hH : Measurable H) (hW : Measurable W)
    (hnon : ∀ w, 0 ≤ S w)
    (F : Measure Real) [IsProbabilityMeasure F]
    (hLaw : P.map (fun w => (S w,H w)) = (P.map S).prod F)
    (hG : Q.map W = (F (Ioi (0:Real)))⁻¹ • F.restrict (Ioi 0)) :
    P.prod Q {p | S p.1 < 4 * max 0 (W p.2)} ≤
      (F (Ioi (0:Real)))⁻¹ * P {w | 0 < H w ∧ S w ≤ H w / (1/4:Real)} := by
  let A := Ioi (0:Real)
  let q := F A
  let mu := P.map S
  let G := Q.map W
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map hS.aemeasurable
  letI : IsProbabilityMeasure G := Measure.isProbabilityMeasure_map hW.aemeasurable
  let C : Set (Real × Real) := {p | 0 < p.2 ∧ p.1 ≤ p.2 / (1/4:Real)}
  have hC : MeasurableSet C := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_fst (measurable_snd.div_const _))
  have hCross : {p : Omega × Xi | S p.1 < 4 * max 0 (W p.2)} ⊆
      (fun p : Omega × Xi => (S p.1,W p.2)) ⁻¹' C := by
    intro p hp
    change S p.1 < 4 * max 0 (W p.2) at hp
    have hpos : 0 < W p.2 := by
      by_contra! h
      rw [max_eq_left h,mul_zero] at hp
      exact (not_lt_of_ge (hnon p.1)) hp
    rw [max_eq_right hpos.le] at hp
    change 0 < W p.2 ∧ S p.1 ≤ W p.2/(1/4:Real)
    exact ⟨hpos,by linarith⟩
  have hMap : (P.prod Q).map (fun p : Omega × Xi => (S p.1,W p.2)) = mu.prod G :=
    (Measure.map_prod_map P Q hS hW).symm
  have hEq : (mu.prod G) C = q⁻¹ * (mu.prod F) C := by
    rw [Measure.prod_apply_symm hC,Measure.prod_apply_symm hC,show G = q⁻¹ • F.restrict A from hG,
      lintegral_smul_measure,← lintegral_indicator measurableSet_Ioi]
    congr 1
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A
    · have hx' : 0 < x := hx
      simp [hx,hx']
    · have he : (fun y : Real => (y,x)) ⁻¹' C = ∅ := by
        ext y
        have hx' : ¬ 0 < x := hx
        simp [C,hx']
      simp [hx,he]
  have hTrans : (mu.prod F) C = P {w | 0 < H w ∧ S w ≤ H w / (1/4:Real)} := by
    rw [← hLaw,Measure.map_apply (hS.prodMk hH) hC]
    rfl
  calc
    _ ≤ (P.prod Q) ((fun p : Omega × Xi => (S p.1,W p.2)) ⁻¹' C) := measure_mono hCross
    _ = (mu.prod G) C := by
      have hfun : Measurable (fun p : Omega × Xi => (S p.1,W p.2)) :=
        (hS.comp measurable_fst).prodMk (hW.comp measurable_snd)
      exact (Measure.map_apply hfun hC).symm.trans (congrArg (fun mu : Measure (Real×Real) => mu C) hMap)
    _ = _ := hEq.trans (congrArg (q⁻¹ * ·) hTrans)


set_option maxHeartbeats 450000 in
theorem solution : IIDMarkEricksonDownCriterion := by
  classical
  intro Omega _ P _ X hm hi hId hU hD
  let F := P.map (X 0)
  letI : IsProbabilityMeasure F := Measure.isProbabilityMeasure_map (hm 0).aemeasurable
  have hPpos : 0 < F (Ioi (0:Real)) := by
    have h := hU.1
    change (∫⁻ x, ENNReal.ofReal x ∂ F) = ⊤ at h
    have ht : 0 < ∫⁻ x, ENNReal.ofReal x ∂ F := by rw [h]; exact bot_lt_top
    have hi : Measurable (fun x : Real => ENNReal.ofReal x) := ENNReal.measurable_ofReal
    rw [lintegral_pos_iff_support hi] at ht
    have he : Function.support (fun x : Real => ENNReal.ofReal x) = Ioi 0 := by
      ext x
      simp [Function.mem_support,ENNReal.ofReal_eq_zero]
    rwa [he] at ht
  let G := (F (Ioi (0:Real)))⁻¹ • F.restrict (Ioi 0)
  obtain ⟨hGprob,hGlaw⟩ := resample_pos_law F hPpos.ne'
  change IsProbabilityMeasure G at hGprob
  letI : IsProbabilityMeasure G := hGprob
  let P₀ := Measure.infinitePi (fun _ : Nat => F)
  let Q := Measure.infinitePi (fun _ : Nat => G)
  let U (n : Nat) (w : Nat → Real) := w n
  let Z (n : Nat) (w : Nat → Real) := max 0 (-w n)
  let W (n : Nat) (v : Nat → Real) := max 0 (v n)
  let S (n : Nat) (w : Nat → Real) := ∑ k ∈ Finset.range n,Z k w
  have hUmeas (n : Nat) : Measurable (U n) := measurable_pi_apply n
  have hUmarg (n : Nat) : P₀.map (U n) = F := Measure.infinitePi_map_eval _ _
  have hVmarg (n : Nat) : Q.map (U n) = G := Measure.infinitePi_map_eval _ _
  have hUind : iIndepFun U P₀ :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hZmeas (n : Nat) : Measurable (Z n) := measurable_const.max (hUmeas n).neg
  have hWmeas (n : Nat) : Measurable (W n) := measurable_const.max (hUmeas n)
  have hZid (n : Nat) : P₀.map (Z n) = P₀.map (Z 0) := by
    have hg : Measurable (fun x : Real => max 0 (-x)) := measurable_const.max measurable_id.neg
    change P₀.map ((fun x : Real => max 0 (-x)) ∘ U n) =
      P₀.map ((fun x : Real => max 0 (-x)) ∘ U 0)
    rw [← Measure.map_map hg (hUmeas n),← Measure.map_map hg (hUmeas 0),hUmarg,hUmarg]
  have hWid (n : Nat) : Q.map (W n) = Q.map (W 0) := by
    have hg : Measurable (fun x : Real => max 0 x) := measurable_const.max measurable_id
    change Q.map ((fun x : Real => max 0 x) ∘ U n) = Q.map ((fun x : Real => max 0 x) ∘ U 0)
    rw [← Measure.map_map hg (hUmeas n),← Measure.map_map hg (hUmeas 0),hVmarg,hVmarg]
  have hZind : iIndepFun Z P₀ :=
    hUind.comp (fun _ x => max 0 (-x)) (fun _ => measurable_const.max measurable_id.neg)
  have hWind : iIndepFun W Q :=
    iIndepFun_infinitePi (X := fun _ x => max 0 x) (fun _ => measurable_const.max measurable_id)
  have hNegInt : (∫⁻ w,ENNReal.ofReal (-U 0 w) ∂ P₀)=⊤ := by
    have hgn : Measurable (fun x : Real => ENNReal.ofReal (-x)) := measurable_id.neg.ennreal_ofReal
    rw [← lintegral_map hgn (hUmeas 0),hUmarg]
    exact hU.2
  have hNeg : 0 < P₀ {w | U 0 w < 0} := by
    have hpos : 0 < ∫⁻ w,ENNReal.ofReal (-U 0 w) ∂ P₀ := by rw [hNegInt]; exact bot_lt_top
    have hgn : Measurable (fun w => ENNReal.ofReal (-U 0 w)) := (hUmeas 0).neg.ennreal_ofReal
    rw [lintegral_pos_iff_support hgn] at hpos
    have he : Function.support (fun w => ENNReal.ofReal (-U 0 w)) = {w | U 0 w < 0} := by
      ext w
      simp [Function.mem_support,ENNReal.ofReal_eq_zero]
    rwa [he] at hpos
  have hZinf : (∫⁻ w,ENNReal.ofReal (Z 0 w) ∂ P₀)=⊤ := by
    have he (w : Nat → Real) : ENNReal.ofReal (Z 0 w)=ENNReal.ofReal (-U 0 w) := by
      dsimp [Z,U]
      by_cases h : 0 ≤ -w 0
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h),ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
    simp_rw [he]
    exact hNegInt
  have hSdiv : ∀ᵐ w ∂ P₀, Tendsto (fun n => S n w / (n:Real)) atTop atTop := by
    simpa only [S,div_eq_inv_mul] using Kyprianou.Ch07.Bridges.iidNonnegativeInfiniteMeanStrongLaw
      P₀ Z hZmeas hZind hZid (fun _ _ => le_max_left _ _) hZinf
  have hRatio : (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x /
      (∫⁻ z,ENNReal.ofReal (min z x) ∂ (P₀.map (Z 0))) ∂ (P₀.map (U 0))) < ⊤ := by
    have hEq (x : Real) : (∫⁻ z,ENNReal.ofReal (min z x) ∂ (P₀.map (Z 0))) =
        iidNegativeTruncatedMean F x := by
      have hg : Measurable (fun z : Real => ENNReal.ofReal (min z x)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.min measurable_const)
      have hg' : Measurable (fun z : Real => ENNReal.ofReal (min (max 0 (-z)) x)) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_id.neg).min measurable_const)
      unfold iidNegativeTruncatedMean
      rw [← hUmarg 0,lintegral_map hg (hZmeas 0),lintegral_map hg' (hUmeas 0)]
    simp_rw [hEq,hUmarg]
    exact hD
  have hUid (n : Nat) : P₀.map (U n) = P₀.map (U 0) :=
    (hUmarg n).trans (hUmarg 0).symm
  have hCross := Kyprianou.Ch07.Bridges.iidFiniteRatioCrossingProbabilitySummable
    P₀ U hUmeas hUind hUid hNeg (1/4) (by norm_num) (by norm_num) hRatio
  obtain ⟨_,_,hPair⟩ := Kyprianou.Ch07.Bridges.iidNegativePartRenewalAndSignedPairLaw
    P₀ U hUmeas hUind hUid hNeg
  have hTail : (∑' n : Nat,(P₀.prod Q) {p | S n p.1 < 4*W n p.2}) < ⊤ := by
    have hEach (n : Nat) : (P₀.prod Q) {p | S n p.1 < 4*W n p.2} ≤
        (F (Ioi 0))⁻¹ * P₀ {w | 0 < U n w ∧ S n w ≤ U n w/(1/4:Real)} := by
      apply crossing_product_upper P₀ Q (S n) (U n) (U n)
        (Finset.measurable_fun_sum _ fun k _ => hZmeas k) (hUmeas n) (hUmeas n)
        (fun w => Finset.sum_nonneg fun k _ => le_max_left _ _) F
      · have he : Kyprianou.Ch05.renewalEpoch (fun j w => max 0 (-U j w)) n = S n := rfl
        have hp := hPair n
        rw [he,hUmarg] at hp
        exact hp
      · exact hVmarg n
    apply (ENNReal.tsum_le_tsum hEach).trans_lt
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hPpos) hCross
  have hDom := Kyprianou.Ch07.Bridges.kestenIndependentPositiveNegativeDomination
    P₀ Q Z hZmeas hZind hZid (fun _ _ => le_max_left _ _) hSdiv
    W hWmeas hWind hWid (fun _ _ => le_max_left _ _) hTail
  let f (p : Real × Real) := if 0 < p.1 then p.2 else p.1
  have hf : Measurable f :=
    measurable_snd.ite (measurableSet_lt measurable_const measurable_fst) measurable_fst
  let pair (p : (Nat → Real) × (Nat → Real)) (n : Nat) := (p.1 n,p.2 n)
  let patch (v : Nat → Real × Real) (n : Nat) := f (v n)
  let Y := patch ∘ pair
  have hpairm : Measurable pair := by fun_prop
  have hpatchm : Measurable patch := measurable_pi_iff.2 fun n => hf.comp (measurable_pi_apply n)
  have hYm : Measurable Y := hpatchm.comp hpairm
  have hYlaw : (P₀.prod Q).map Y = P₀ := by
    rw [show Y = patch ∘ pair from rfl, ← Measure.map_map hpatchm hpairm]
    rw [show (P₀.prod Q).map pair = Measure.infinitePi (fun _ : Nat => F.prod G) from
      Kyprianou.Ch07.Bridges.independentProductSequencePairLaw F G]
    change (Measure.infinitePi (fun _ : Nat => F.prod G)).map (fun v n => f (v n)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => hf)]
    simp_rw [show (F.prod G).map f = F from hGlaw]
    rfl
  let Good := {v : Nat → Real | Tendsto (fun n => iidMarkAverage U n v) atTop atBot}
  have hGoodMeas : MeasurableSet Good := measurableSet_tendsto atBot (fun n =>
    measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => hUmeas i)))
  have hYgood : ∀ᵐ p ∂ (P₀.prod Q), Y p ∈ Good := by
    filter_upwards [hDom] with p hp
    change Tendsto (fun n : Nat => (n:Real)⁻¹ * ∑ i ∈ Finset.range n,Y p i) atTop atBot
    apply tendsto_atBot_mono' atTop _ hp
    exact Eventually.of_forall fun n => by
      change (n:Real)⁻¹ * (∑ i ∈ Finset.range n,Y p i) ≤
        ((∑ i ∈ Finset.range n,W i p.2) - (∑ i ∈ Finset.range n,Z i p.1))/(n:Real)
      rw [← div_eq_inv_mul, ← Finset.sum_sub_distrib]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply Finset.sum_le_sum
      intro i _
      change (if 0 < p.1 i then p.2 i else p.1 i) ≤ max 0 (p.2 i) - max 0 (-p.1 i)
      split
      · rename_i h
        rw [max_eq_left (show -p.1 i ≤ 0 by linarith),sub_zero]
        exact le_max_right _ _
      · rename_i h
        rw [max_eq_right (show 0 ≤ -p.1 i by linarith)]
        linarith [le_max_left (0:Real) (p.2 i)]
  have hGood : ∀ᵐ v ∂ P₀, v ∈ Good := by
    rw [← hYlaw]
    exact (ae_map_iff hYm.aemeasurable hGoodMeas).2 hYgood
  have hPathLaw : P.map (fun w n => X n w) = P₀ := by
    rw [hi.map_fun_eq_infinitePi_map hm]
    simp_rw [hId]
    rfl
  rw [← hPathLaw] at hGood
  exact (ae_map_iff (measurable_pi_iff.2 hm).aemeasurable hGoodMeas).1 hGood

