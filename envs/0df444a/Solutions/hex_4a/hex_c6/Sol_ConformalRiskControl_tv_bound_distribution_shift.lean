-- Prove2me | solution 1 for ConformalRiskControl.tv_bound_distribution_shift
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:07:30.711261+00:00
-- url     : https://prove2.me/submissions/028dcb44-b1e6-47e1-84e0-dcefc001de65

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Type*} [MeasurableSpace Z] (n : ℕ) (hn : 0 < n)
    (Zs : Fin (n + 1) → Ω → Z) (hZ : ∀ i, Measurable (Zs i)) (hind : iIndepFun Zs P)
    (Λ : Set ℝ) (hΛ : IsCompact Λ) (hΛne : Λ.Nonempty) (B α : ℝ) (hαB : α < B)
    (ℓ : Z → ℝ → ℝ) (hℓ : ∀ x ∈ Λ, Measurable fun z => ℓ z x)
    (hanti : ∀ z, AntitoneOn (ℓ z) Λ) (hrc : ∀ z, IsRightContOn Λ (ℓ z))
    (hbd : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (ℓ (Zs i ω)) ∧ ∀ x ∈ Λ, 0 ≤ ℓ (Zs i ω) x) :
    upperExp P B (fun ω =>
        ℓ (Zs (Fin.last n) ω) (lhat Λ B α (fun i : Fin n => ℓ (Zs i.castSucc ω)))) ≤
      ((α + B * ∑ i : Fin n, tvDist (P.map (Zs i.castSucc)) (P.map (Zs (Fin.last n))) : ℝ)
        : EReal) ∧
    ∀ a b : ℝ, a < b → Λ = Set.Icc a b →
      (∀ x ∈ Set.Ioc a b, P {ω | 0 < jump (ℓ (Zs (Fin.last n) ω)) x} = 0) →
      (∀ᵐ ω ∂P, α ≤ ℓ (Zs (Fin.last n) ω) a) →
      ((α - B * (2 / (n + 1) +
          ∑ i : Fin n, tvDist (P.map (Zs i.castSucc)) (P.map (Zs (Fin.last n)))) : ℝ) : EReal) ≤
        upperExp P B (fun ω =>
          ℓ (Zs (Fin.last n) ω) (lhat Λ B α (fun i : Fin n => ℓ (Zs i.castSucc ω)))) := by
  classical
  have eventBound (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (A : Set Z) (hA : MeasurableSet A) : |(μ A).toReal - (ν A).toReal| ≤ tvDist μ ν := by
    unfold tvDist
    refine le_csSup (s := {r : ℝ | ∃ D : Set Z, MeasurableSet D ∧ r = |(μ D).toReal - (ν D).toReal|}) ?_ ⟨A,hA,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨D,_,rfl⟩
    have hμ : (μ D).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
    have hν : (ν D).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν))
    have hμ0 : 0 ≤ (μ D).toReal := ENNReal.toReal_nonneg
    have hν0 : 0 ≤ (ν D).toReal := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have common (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
      ∃ C : Measure Z, C ≤ μ ∧ C ≤ ν ∧ 1 - C.real Set.univ ≤ tvDist μ ν := by
    obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
    let C := μ.restrict s + ν.restrict sᶜ
    refine ⟨C, ?_, ?_, ?_⟩
    · calc
        _ ≤ μ.restrict s + μ.restrict sᶜ := add_le_add le_rfl hs.ge_on_compl
        _ = μ := Measure.restrict_add_restrict_compl hs.measurableSet
    · calc
        _ ≤ ν.restrict s + ν.restrict sᶜ := add_le_add hs.le_on le_rfl
        _ = ν := Measure.restrict_add_restrict_compl hs.measurableSet
    · have hc : C.real Set.univ = μ.real s + ν.real sᶜ := by
        simp [C, Measure.real, ENNReal.toReal_add]
      rw [measureReal_compl hs.measurableSet, probReal_univ (μ := ν)] at hc
      have H : |μ.real s - ν.real s| ≤ tvDist μ ν := eventBound μ ν s hs.measurableSet
      linarith [neg_abs_le (μ.real s - ν.real s)]
  have productCommon (μ ν : Fin (n+1) → Measure Z)
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
      ∃ C : Measure (Fin (n+1) → Z), C ≤ Measure.pi μ ∧ C ≤ Measure.pi ν ∧
        1 - C.real Set.univ ≤ ∑ i, tvDist (μ i) (ν i) := by
    choose c hp hq hd using fun i => common (μ i) (ν i)
    haveI : ∀ i, IsFiniteMeasure (c i) := fun i => isFiniteMeasure_of_le _ (hp i)
    have mono (N : Fin (n+1) → Measure Z) (hh : ∀ i, c i ≤ N i) :
        Measure.pi c ≤ Measure.pi N := by
      apply Measure.le_iff.mpr
      intro A hA
      have H : (Measure.pi c).toOuterMeasure ≤ OuterMeasure.pi (fun j => (N j).toOuterMeasure) := by
        apply OuterMeasure.le_pi.mpr
        intro s _
        change Measure.pi c _ ≤ ∏ j, N j (s j)
        rw [Measure.pi_pi]
        exact Finset.prod_le_prod' fun j _ => hh j _
      conv_rhs => rw [Measure.pi, toMeasure_apply _ _ hA]
      exact H A
    refine ⟨_, mono μ hp, mono ν hq, ?_⟩
    have hmass (i) : (c i).real Set.univ ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top (μ i) Set.univ) (hp i Set.univ)
    have H (s : Finset (Fin (n+1))) :
        1 - ∏ i ∈ s, (c i).real Set.univ ≤ ∑ i ∈ s, tvDist (μ i) (ν i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hprod : ∏ j ∈ s, (c j).real Set.univ ≤ 1 :=
          Finset.prod_le_one (fun _ _ => measureReal_nonneg) (fun j _ => hmass j)
        nlinarith [hd i, mul_nonneg (sub_nonneg.mpr (hmass i)) (sub_nonneg.mpr hprod)]
    simpa [Measure.real, Measure.pi_univ, ENNReal.toReal_prod] using H Finset.univ
  let μ := fun i => P.map (Zs i)
  let ν := μ (Fin.last n)
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => Measure.isProbabilityMeasure_map (hZ i).aemeasurable
  haveI : IsProbabilityMeasure ν := ‹∀ i, IsProbabilityMeasure (μ i)› _
  let Δ := ∑ i : Fin n, tvDist (μ i.castSucc) ν
  have hprod := hind.map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)
  obtain ⟨C,hCμ,hCν,hC⟩ := productCommon μ (fun _ => ν)
  haveI : IsFiniteMeasure C := isFiniteMeasure_of_le _ hCμ
  have hdself : tvDist ν ν = 0 := by
    unfold tvDist
    have he : {r : ℝ | ∃ A : Set Z, MeasurableSet A ∧ r = |(ν A).toReal - (ν A).toReal|} = {0} := by
      ext r
      constructor
      · rintro ⟨A,_,rfl⟩
        simp
      · rintro (rfl : r = 0)
        exact ⟨∅,MeasurableSet.empty,by simp⟩
    rw [he, csSup_singleton]
  rw [Fin.sum_univ_castSucc] at hC
  change 1 - C.real Set.univ ≤ Δ + tvDist ν ν at hC
  rw [hdself,add_zero] at hC
  have transfer (M N : Measure (Fin (n+1) → Z)) [IsProbabilityMeasure M]
      (hM : C ≤ M) (hN : C ≤ N) (f : (Fin (n+1) → Z) → ENNReal)
      (hf : ∀ z, f z ≤ ENNReal.ofReal B) :
      ∫⁻ z, f z ∂M ≤ ENNReal.ofReal B * ENNReal.ofReal Δ + ∫⁻ z, f z ∂N := by
    have hres : (M-C) Set.univ ≤ ENNReal.ofReal Δ := by
      rw [Measure.sub_apply MeasurableSet.univ hM, measure_univ]
      have H := ENNReal.ofReal_le_ofReal hC
      rw [ENNReal.ofReal_sub _ (measureReal_nonneg (μ := C) (s := Set.univ)), ENNReal.ofReal_one] at H
      change 1 - ENNReal.ofReal (C Set.univ).toReal ≤ _ at H
      rwa [ENNReal.ofReal_toReal (measure_ne_top C Set.univ)] at H
    calc
      _ = (∫⁻ z, f z ∂(M-C)) + ∫⁻ z, f z ∂C := by
        rw [← lintegral_add_measure, Measure.sub_add_cancel_of_le hM]
      _ ≤ (∫⁻ _, ENNReal.ofReal B ∂(M-C)) + ∫⁻ z, f z ∂N :=
        add_le_add (lintegral_mono hf) (lintegral_mono' hN le_rfl)
      _ ≤ _ := by
        rw [lintegral_const]
        exact add_le_add (mul_le_mul_of_nonneg_left hres zero_le) le_rfl
  have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
  let top : Λ := ⟨sSup Λ, htop⟩
  let d (q : ℚ) : Λ :=
    if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
      ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
    else
      top
  have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
      x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
    have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
    have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
    have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
    rw [hd_eq]
    exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
  let budget (z : Fin (n+1) → Z) (x : ℝ) :=
    (n:ℝ)/(n+1)*empRisk (fun i : Fin n => ℓ (z i.castSucc)) x + B/(n+1)
  let S (z : Fin (n+1) → Z) := {x ∈ Λ | budget z x ≤ α}
  let T (z : Fin (n+1) → Z) := infOrMax Λ (S z)
  let D (z : Fin (n+1) → Z) (x : ℝ) := ENNReal.ofReal (B - ℓ (z (Fin.last n)) x)
  let F (z : Fin (n+1) → Z) := ⨅ q : ℚ,
    if budget z (d q) ≤ α then D z (d q) else D z top
  have hmF : Measurable F := by
    apply Measurable.iInf
    intro q
    have hm (i : Fin (n+1)) (x : Λ) : Measurable fun z : Fin (n+1) → Z => ℓ (z i) x :=
      (hℓ _ x.2).comp (measurable_pi_apply i)
    apply Measurable.ite
    · refine measurableSet_le ?_ measurable_const
      exact (measurable_const.mul ((Finset.univ.measurable_sum fun i _ =>
        hm (Fin.castSucc i) (d q)).div_const _)).add measurable_const
    · exact (measurable_const.sub (hm _ (d q))).ennreal_ofReal
    · exact (measurable_const.sub (hm _ top)).ennreal_ofReal
  have hFeq (z) : F z = D z (T z) := by
    by_cases hs : (S z).Nonempty
    · have hsub : S z ⊆ Λ := fun _ hx => hx.1
      have hbdS := hΛ.bddBelow.mono hsub
      have ht : T z = sInf (S z) := if_pos hs
      have hx := closure_minimal hsub hΛ.isClosed (csInf_mem_closure hs hbdS)
      have hmin : budget z (sInf (S z)) ≤ α := by
        have hc : ContinuousWithinAt (budget z) (Λ ∩ Set.Ici (sInf (S z))) (sInf (S z)) := by
          refine ContinuousWithinAt.add ?_ continuousWithinAt_const
          apply continuousWithinAt_const.mul
          apply ContinuousWithinAt.div_const
          exact tendsto_finsetSum _ (fun i _ => (hrc (z (Fin.castSucc i)) _ hx).tendsto)
        exact (hc.mono fun y (hy : y ∈ S z) => ⟨hsub hy, csInf_le hbdS hy⟩).closure_le
          (csInf_mem_closure hs hbdS) continuousWithinAt_const (fun y hy => hy.2)
      rw [ht]
      refine le_antisymm ?_ ?_
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε' : (0:ℝ) < (ε:ℝ) := by exact_mod_cast hε
        let x := sInf (S z)
        obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc (z (Fin.last n)) x hx) _ hε'
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
        have hd := hd_sandwich hx hq.le
        have hdist : dist (d q : ℝ) x < δ := by
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]
          linarith [hd.2]
        have hv := H ⟨(d q).2,hd.1⟩ hdist
        rw [Real.dist_eq,abs_lt] at hv
        have hf : budget z (d q) ≤ α := by
          refine le_trans ?_ hmin
          refine add_le_add ?_ le_rfl
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum fun j _ => hanti _ hx (d q).2 hd.1
        refine (iInf_le _ q).trans ?_
        rw [if_pos hf]
        exact (ENNReal.ofReal_le_ofReal (show B - ℓ (z (Fin.last n)) (d q) ≤
          (B - ℓ (z (Fin.last n)) x) + (ε:ℝ) by linarith [hv.1])).trans
            (by simpa [D,x] using ENNReal.ofReal_add_le (p := B - ℓ (z (Fin.last n)) x) (q := (ε:ℝ)))
      · apply le_iInf
        intro q
        split_ifs with hf
        · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
            (hanti _ hx (d q).2 (csInf_le hbdS ⟨(d q).2,hf⟩)) B)
        · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
            (hanti _ hx htop (le_csSup hΛ.bddAbove hx)) B)
    · have H (q : ℚ) : ¬ budget z (d q) ≤ α := fun h => hs ⟨_,(d q).2,h⟩
      simp [F,H,T,infOrMax,hs,top]
  let R := Measure.pi (fun _ : Fin (n+1) => P)
  let Y (w : Fin (n+1) → Ω) (i : Fin (n+1)) := Zs (Fin.last n) (w i)
  let X (ω : Ω) (i : Fin (n+1)) := Zs i ω
  let L (i : Fin (n+1)) (w : Fin (n+1) → Ω) := ℓ (Y w i)
  let M := Measure.pi μ
  let N := Measure.pi (fun _ : Fin (n+1) => ν)
  have mapY : R.map Y = N := Measure.pi_map_pi (fun _ => (hZ (Fin.last n)).aemeasurable)
  have hX : Measurable X := measurable_pi_lambda _ hZ
  have hY : Measurable Y := measurable_pi_lambda _ fun i => (hZ _).comp (measurable_pi_apply i)
  have bdR : ∀ᵐ w ∂ R, ∀ i, LossBounds Λ B α (L i w) ∧ ∀ x ∈ Λ, 0 ≤ L i w x := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin (n+1) => P) i).quasiMeasurePreserving.ae
      (hbd.mono fun ω h => h (Fin.last n))
  have hT (z) : T z ∈ Λ := by
    have hs : S z ⊆ Λ := fun _ h => h.1
    by_cases h : (S z).Nonempty
    · rw [show T z = sInf (S z) from if_pos h]
      exact closure_minimal hs hΛ.isClosed (csInf_mem_closure h (hΛ.bddBelow.mono hs))
    · simpa [T,infOrMax,h] using htop
  let G z := min (F z) (ENNReal.ofReal B)
  have hmG : Measurable G := hmF.min measurable_const
  have hG (z) (h : ∀ x ∈ Λ, 0 ≤ ℓ (z (Fin.last n)) x) : G z = D z (T z) := by
    unfold G
    rw [hFeq, min_eq_left (ENNReal.ofReal_le_ofReal (sub_le_self _ (h _ (hT z))))]
  let I (m : Measure (Fin (n+1) → Z)) := ∫⁻ z, G z ∂m
  have finiteI (m : Measure (Fin (n+1) → Z)) [IsProbabilityMeasure m] : I m ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
    simpa using (lintegral_mono (μ := m) (show ∀ z, G z ≤ ENNReal.ofReal B from fun z => min_le_right ..))
  have hB : 0 ≤ B := by
    obtain ⟨ω,h⟩ := hbd.exists
    exact ((h (Fin.last n)).2 _ htop).trans ((h (Fin.last n)).1.1 _ htop)
  have hΔ : 0 ≤ Δ := by
    apply Finset.sum_nonneg
    intro i _
    simpa using eventBound (μ i.castSucc) ν ∅ MeasurableSet.empty
  have compare (m m' : Measure (Fin (n+1) → Z)) [IsProbabilityMeasure m] [IsProbabilityMeasure m']
      (hm : C ≤ m) (hm' : C ≤ m') :
      (I m).toReal ≤ B * Δ + (I m').toReal := by
    have H : I m ≤ ENNReal.ofReal B * ENNReal.ofReal Δ + I m' :=
      transfer m m' hm hm' G (fun _ => min_le_right ..)
    simpa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (finiteI m'),
      ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hΔ] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,finiteI m'⟩) H
  have eX : upperExp P B (fun ω => ℓ (X ω (Fin.last n)) (T (X ω))) = ((B - (I M).toReal : ℝ) : EReal) := by
    have e : I M = ∫⁻ ω, D (X ω) (T (X ω)) ∂P := by
      unfold I M
      rw [← hprod, lintegral_map hmG hX]
      exact lintegral_congr_ae (hbd.mono fun ω h => hG _ (h _).2)
    unfold upperExp
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal (finiteI M), e]
  have eY : upperExp R B (fun w => L (Fin.last n) w (T (Y w))) = ((B - (I N).toReal : ℝ) : EReal) := by
    have e : I N = ∫⁻ w, D (Y w) (T (Y w)) ∂ R := by
      unfold I
      rw [← mapY, lintegral_map hmG hY]
      exact lintegral_congr_ae (bdR.mono fun w h => hG _ (h _).2)
    unfold upperExp
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal (finiteI N), e]
  have iid : IsIID R Λ L := by
    let f (ω : Ω) (x : Λ) := ℓ (Zs (Fin.last n) ω) x
    have hf : Measurable f := measurable_pi_lambda _ fun x => (hℓ _ x.2).comp (hZ _)
    refine ⟨fun i x hx => ((hℓ x hx).comp (hZ _)).comp (measurable_pi_apply i),
      iIndepFun_pi (μ := fun _ : Fin (n+1) => P) (X := fun _ => f) (fun _ => hf.aemeasurable), ?_⟩
    intro i j
    have law (i : Fin (n+1)) : R.map (f ∘ Function.eval i) = P.map f := by
      rw [← Measure.map_map hf (measurable_pi_apply i), (measurePreserving_eval (fun _ : Fin (n+1) => P) i).map_eq]
    exact ⟨(hf.comp (measurable_pi_apply i)).aemeasurable,
      (hf.comp (measurable_pi_apply j)).aemeasurable,(law i).trans (law j).symm⟩
  have hexch : IsExchangeable R Λ L := by
    refine ⟨iid.1, fun σ => ?_⟩
    let f (i : Fin (n+1)) (ω : Fin (n+1) → Ω) (x : Λ) := L i ω x
    have hm (i) : AEMeasurable (f i) R := (measurable_pi_lambda _ fun (x : Λ) => iid.1 i x.1 x.2).aemeasurable
    have hi : iIndepFun f R := iid.2.1
    have hp := iIndepFun.precomp σ.injective hi
    change R.map (fun ω i => f (σ i) ω) = R.map (fun ω i => f i ω)
    rw [hp.map_fun_eq_pi_map (fun i => hm (σ i)), hi.map_fun_eq_pi_map hm]
    congr 1
    funext i
    exact (iid.2.2 (σ i) i).map_eq
  let W := Fin (n+1) → Ω
  have upper (P : Measure W)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (Λ : Set ℝ) (hΛ : IsCompact Λ)
    (hΛne : Λ.Nonempty) (B α : ℝ) (hαB : α < B) (L : Fin (n + 1) → W → ℝ → ℝ)
    (hexch : IsExchangeable P Λ L) (hanti : ∀ i ω, AntitoneOn (L i ω) Λ)
    (hrc : ∀ i ω, IsRightContOn Λ (L i ω)) (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (L i ω)) :
    upperExp P B (fun ω => L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)))
      ≤ (α : EReal) := by
    classical
    have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
        (hS : S = {x ∈ Λ | f x ≤ α}) (hne : S.Nonempty) : sInf S ∈ S := by
      have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ α}).1
      have bd := hΛ.bddBelow.mono sub
      have hcl := csInf_mem_closure hne bd
      have hx := (closure_minimal sub hΛ.isClosed) hcl
      have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
        fun x h => ⟨sub h, csInf_le bd h⟩)
      nth_rw 1 [hS]
      exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ α}).2)⟩
    have hcomp (ω : W) (hb : ∀ i, LossBounds Λ B α (L i ω)) (x : ℝ) (hx : x ∈ Λ) :
        empRisk (fun i => L i ω) x ≤ (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x+B/(n+1) := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have H := (hb (Fin.last n)).1 x hx
      unfold empRisk
      rw [Fin.sum_univ_castSucc]
      push_cast
      field_simp [hn']
      nlinarith
    let full (ω : W) := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ α}
    have hdet (ω : W) (hb : ∀ i, LossBounds Λ B α (L i ω)) :
        sInf (full ω) ∈ full ω ∧
        L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)) ≤
          L (Fin.last n) ω (sInf (full ω)) := by
      have htop := hΛ.sSup_mem hΛne
      have hne : (full ω).Nonempty := by
        refine ⟨sSup Λ,htop,?_⟩
        apply (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
        calc
          _ ≤ ∑ _ : Fin (n+1), α := Finset.sum_le_sum fun i _ => (hb i).2
          _ = _ := by simp [mul_comm]
      have hrcF : IsRightContOn Λ (empRisk (fun i => L i ω)) := by
        intro x hx
        apply ContinuousWithinAt.div_const
        exact tendsto_finsetSum _ (fun i _ => (hrc i ω x hx).tendsto)
      have hmin := attain _ hrcF (full ω) rfl hne
      refine ⟨hmin, ?_⟩
      let S := {x ∈ Λ | (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1) ≤ α}
      have sub : S ⊆ full ω := fun x hx => ⟨hx.1,(hcomp ω hb x hx.1).trans hx.2⟩
      have subΛ : full ω ⊆ Λ := fun _ h => h.1
      change L (Fin.last n) ω (infOrMax Λ S) ≤ _
      unfold infOrMax
      split_ifs with hs
      · have H := csInf_mem_closure hs (hΛ.bddBelow.mono (sub.trans subΛ))
        apply hanti _ _ hmin.1 (closure_minimal (sub.trans subΛ) hΛ.isClosed H)
        exact le_csInf hs fun x hx => csInf_le (hΛ.bddBelow.mono subΛ) (sub hx)
      · exact hanti _ _ hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)
    have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
    let top : Λ := ⟨sSup Λ, htop⟩
    let d (q : ℚ) : Λ :=
      if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
        ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
      else
        top
    have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
        x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
      have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
      have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
      have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
      rw [hd_eq]
      exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
    let Φ (i : Fin (n + 1)) (z : Fin (n + 1) → Λ → ℝ) : ENNReal :=
      ⨅ q : ℚ,
        if (∑ j : Fin (n + 1), z j (d q)) / ((n + 1 : ℕ) : ℝ) ≤ α then
          ENNReal.ofReal (B - z i (d q))
        else
          ENNReal.ofReal (B - z i top)
    have hmeas_eval (j : Fin (n + 1)) (x : Λ) :
        Measurable fun z : Fin (n + 1) → Λ → ℝ => z j x :=
      (measurable_pi_apply x).comp (measurable_pi_apply j)
    have hmeas_Φ (i : Fin (n + 1)) : Measurable (Φ i) := by
      refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
      · exact measurableSet_le
          ((Finset.univ.measurable_sum fun j _ => hmeas_eval j (d q)).div_const _)
          measurable_const
      · exact (measurable_const.sub (hmeas_eval i (d q))).ennreal_ofReal
      · exact (measurable_const.sub (hmeas_eval i top)).ennreal_ofReal
    let Z_map (ω : W) : Fin (n + 1) → Λ → ℝ := fun j (x : Λ) => L j ω x
    have hmeas_Z : Measurable Z_map :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 j x.1 x.2
    have hmeas_Z_perm (σ : Equiv.Perm (Fin (n + 1))) :
        Measurable (fun ω j (x : Λ) => L (σ j) ω x) :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 (σ j) x.1 x.2
    have hΦ_eq (ω : W) (hb : ∀ j, LossBounds Λ B α (L j ω)) (i : Fin (n + 1)) :
        Φ i (Z_map ω) = ENNReal.ofReal (B - L i ω (sInf (full ω))) := by
      have hmin := (hdet ω hb).1
      refine le_antisymm ?_ ?_
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        let x := sInf (full ω)
        obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc i ω x hmin.1) _ hε'
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
        have hd := hd_sandwich hmin.1 hq.le
        have hdist : dist (d q : ℝ) x < δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2]
        have hv := H ⟨(d q).2,hd.1⟩ hdist
        rw [Real.dist_eq, abs_lt] at hv
        have hf : (∑ j, Z_map ω j (d q)) / ((n+1:ℕ):ℝ) ≤ α :=
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hanti j ω hmin.1 (d q).2 hd.1) (by positivity)).trans hmin.2
        unfold Φ
        refine (iInf_le _ q).trans ?_
        rw [if_pos hf]
        calc
          _ ≤ ENNReal.ofReal ((B - L i ω x) + (ε:ℝ)) := ENNReal.ofReal_le_ofReal (by change B - L i ω (d q) ≤ _; linarith [hv.1])
          _ ≤ _ := by simpa [x] using ENNReal.ofReal_add_le (p := B-L i ω x) (q := (ε:ℝ))
      · apply le_iInf
        intro q
        split_ifs with hf
        · apply ENNReal.ofReal_le_ofReal
          exact sub_le_sub_left (hanti i ω hmin.1 (d q).2 (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : full ω ⊆ Λ)) ⟨(d q).2,hf⟩)) B
        · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti i ω hmin.1 htop (le_csSup hΛ.bddAbove hmin.1)) B)
    let D (i : Fin (n+1)) := ∫⁻ ω, Φ i (Z_map ω) ∂P
    have heq (i : Fin (n+1)) : D i = D (Fin.last n) := by
      let σ := Equiv.swap (Fin.last n) i
      have hs (ω : W) : Φ (Fin.last n) (fun j x => L (σ j) ω x) = Φ i (Z_map ω) := by
        unfold Φ
        congr 1
        funext q
        simp only [Z_map, σ, Equiv.swap_apply_left]
        rw [Equiv.sum_comp (Equiv.swap (Fin.last n) i) (fun j => L j ω (d q))]
      unfold D
      simp_rw [← hs]
      rw [← lintegral_map (hmeas_Φ _) (hmeas_Z_perm σ), hexch.2 σ, lintegral_map (hmeas_Φ _) hmeas_Z]
    let k : ENNReal := (n+1:ℕ)
    let c := ENNReal.ofReal (B-α)
    have hsum : ∀ᵐ ω ∂P, k*c ≤ ∑ i, Φ i (Z_map ω) := by
      filter_upwards [h5] with ω hb
      simp_rw [hΦ_eq ω hb]
      let x := sInf (full ω)
      have hm := (hdet ω hb).1
      have H := (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).1 hm.2
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 ((hb i).1 _ hm.1))]
      have R : ((n+1:ℕ):ℝ)*(B-α) ≤ ∑ i, (B - L i ω (sInf (full ω))) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      simpa only [k,c, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] using ENNReal.ofReal_le_ofReal R
    have H := lintegral_mono_ae hsum
    rw [lintegral_const, measure_univ, mul_one, lintegral_finsetSum Finset.univ (f := fun i ω => Φ i (Z_map ω)) (fun i _ => (hmeas_Φ i).comp hmeas_Z)] at H
    change k*c ≤ ∑ i, D i at H
    have H' : c ≤ D (Fin.last n) := by
      apply (ENNReal.mul_le_mul_iff_right (a := k) (by simp [k]) (by simp [k])).1
      calc
        _ ≤ _ := H
        _ = _ := by simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k]
    let X (ω : W) := L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω))
    have HH : c ≤ ∫⁻ ω, ENNReal.ofReal (B-X ω) ∂P := by
      refine H'.trans (lintegral_mono_ae ?_)
      filter_upwards [h5] with ω hb
      rw [hΦ_eq ω hb]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdet ω hb).2 B)
    have HH' := EReal.coe_ennreal_le_coe_ennreal_iff.2 HH
    dsimp only [c] at HH'
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast sub_nonneg.mpr hαB.le)] at HH'
    unfold upperExp
    calc
      _ ≤ (B:EReal) - ((B-α:ℝ):EReal) := EReal.sub_le_sub le_rfl HH'
      _ = _ := by norm_cast; ring
  have lower (P : Measure W)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (a b : ℝ) (hab : a < b) (B α : ℝ)
    (hαB : α < B) (L : Fin (n + 1) → W → ℝ → ℝ) (hiid : IsIID P (Set.Icc a b) L)
    (hanti : ∀ i ω, AntitoneOn (L i ω) (Set.Icc a b))
    (hrc : ∀ i ω, IsRightContOn (Set.Icc a b) (L i ω))
    (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds (Set.Icc a b) B α (L i ω))
    (hnonneg : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x)
    (hjump : ∀ i, ∀ x ∈ Set.Ioc a b, P {ω | 0 < jump (L i ω) x} = 0)
    (hend : ∀ᵐ ω ∂P, ∀ i, α ≤ L i ω a) :
    ((α - 2 * B / (n + 1) : ℝ) : EReal) ≤
      upperExp P B (fun ω =>
        L (Fin.last n) ω (lhat (Set.Icc a b) B α (fun i : Fin n => L i.castSucc ω))) := by
    classical
    have hbudget (ω : W) (hω : ∀ i, LossBounds (Set.Icc a b) B α (L i ω))
        (h0 : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x) (x : ℝ) (hx : x ∈ Set.Icc a b) :
        (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1)
          ≤ empRisk (fun i => L i ω) x + B/(n+1) := by
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have H := h0 (Fin.last n) x hx
      unfold empRisk
      rw [Fin.sum_univ_castSucc (fun i => L i ω x)]
      push_cast
      field_simp [hn']
      nlinarith
    let Λ := Set.Icc a b
    have hΛ : IsCompact Λ := isCompact_Icc
    have hΛne : Λ.Nonempty := ⟨a, le_rfl, hab.le⟩
    have hbtop : sSup Λ = b := csSup_Icc hab.le
    have hB : 0 ≤ B := by
      obtain ⟨ω,hω,hω'⟩ := (h5.and hnonneg).exists
      exact (hω' (Fin.last n) a ⟨le_rfl,hab.le⟩).trans ((hω _).1 _ ⟨le_rfl,hab.le⟩)
    let τ := α - B / (n+1)
    let γ := α - 2*B / (n+1)
    have hγ : γ ≤ α := sub_le_self _ (by positivity : 0 ≤ 2*B / ((n:ℝ)+1))
    have jumpBound
      (m : ℕ) (hm : 0 < m) (a b : ℝ) (hab : a < b) (B : ℝ) (L : Fin m → W → ℝ → ℝ)
      (hiid : IsIID P (Set.Icc a b) L) (hanti : ∀ i ω, AntitoneOn (L i ω) (Set.Icc a b))
      (hrc : ∀ i ω, IsRightContOn (Set.Icc a b) (L i ω))
      (hbd : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
      (hjump : ∀ i, ∀ x ∈ Set.Ioc a b, P {ω | 0 < jump (L i ω) x} = 0) :
      ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc a b, jump (empRisk fun i => L i ω) x ≤ B / m := by
      classical
      have randomCross (i : Fin m) (r : ℚ) (t : ℝ) (ht : t ∈ Set.Ioc a b) :
          P {ω | L i ω t < r ∧ (r:ℝ) < Function.leftLim (L i ω) t} = 0 := by
        apply measure_mono_null _ (hjump i t ht)
        intro ω h
        change 0 < Function.leftLim (L i ω) t - L i ω t
        exact sub_pos.mpr (h.1.trans h.2)
      have rationalWitness (i : Fin m) (ω : W) (t : ℝ) (h : 0 < jump (L i ω) t) :
          ∃ r : ℚ, L i ω t < r ∧ (r:ℝ) < Function.leftLim (L i ω) t :=
        exists_rat_btwn (sub_pos.mp h)
      have jumpAverage (ω : W) (hb : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
          (x : ℝ) (hx : x ∈ Set.Ioc a b) :
          jump (empRisk fun i => L i ω) x = (∑ i, jump (L i ω) x) / m := by
        have ht (i : Fin m) : Tendsto (L i ω) (nhdsWithin x (Set.Iio x)) (nhds (Function.leftLim (L i ω) x)) := by
          obtain ⟨g,hg,he⟩ := (hanti i ω).exists_antitone_extension
            (show BddBelow (L i ω '' Set.Icc a b) from ⟨0,by rintro _ ⟨t,ht,rfl⟩; exact (hb i t ht).1⟩)
            (show BddAbove (L i ω '' Set.Icc a b) from ⟨B,by rintro _ ⟨t,ht,rfl⟩; exact (hb i t ht).2⟩)
          have eq : g =ᶠ[nhdsWithin x (Set.Iio x)] L i ω := by
            filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with t ht ht'
            exact (he ⟨ht'.le, (show t < x from ht).le.trans hx.2⟩).symm
          have H := (hg.tendsto_leftLim x).congr' eq
          rwa [leftLim_eq_of_tendsto H]
        have H := (tendsto_finsetSum Finset.univ fun i _ => ht i).div_const (m:ℝ)
        unfold jump empRisk
        rw [leftLim_eq_of_tendsto H, Finset.sum_sub_distrib, sub_div]
      have reduce (ω : W) (hb : ∀ i, ∀ x ∈ Set.Icc a b, 0 ≤ L i ω x ∧ L i ω x ≤ B)
          (x : ℝ) (hx : x ∈ Set.Ioc a b)
          (hdis : ∀ i j, 0 < jump (L i ω) x → 0 < jump (L j ω) x → i = j) :
          jump (empRisk fun i => L i ω) x ≤ B / m := by
        rw [jumpAverage ω hb x hx]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
        have hx' : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2⟩
        have hB := (hb ⟨0,hm⟩ x hx').1.trans (hb ⟨0,hm⟩ x hx').2
        by_cases H : ∃ i, 0 < jump (L i ω) x
        · obtain ⟨i,hi⟩ := H
          have he : ∀ᶠ t in nhdsWithin x (Set.Iio x), L i ω t ≤ B := by
            filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with t ht ha
            exact (hb i t ⟨ha.le,(show t < x from ht).le.trans hx.2⟩).2
          have hleft : Function.leftLim (L i ω) x ≤ B := by
            by_cases H : ∃ y, Tendsto (L i ω) (nhdsWithin x (Set.Iio x)) (nhds y)
            · exact le_of_tendsto (tendsto_leftLim_of_tendsto H) he
            · rw [leftLim_eq_of_not_tendsto _ H]
              exact (hb i x hx').2
          calc
            _ ≤ ∑ j : Fin m, (if j = i then B else 0) := by
              apply Finset.sum_le_sum
              intro j _
              split_ifs with e
              · subst j; unfold jump; linarith [(hb i x hx').1]
              · exact le_of_not_gt (fun hj => e (hdis _ _ hj hi))
            _ = B := by simp
        · push_neg at H
          exact (Finset.sum_nonpos fun i _ => H i).trans hB
      let Q := {q : ℚ // (q : ℝ) ∈ Set.Ioo a b}
      obtain ⟨q₀,hq₀,hq₁⟩ := exists_rat_btwn hab
      letI : Nonempty Q := ⟨⟨q₀,hq₀,hq₁⟩⟩
      let path (i : Fin m) (ω : W) (x : Set.Icc a b) := L i ω x
      let point (q : Q) : Set.Icc a b := ⟨(q.val : ℝ),q.property.1.le,q.property.2.le⟩
      let score (r : ℚ) (f : Set.Icc a b → ℝ) (q : Q) : ℝ :=
        if f (point q) < r then (point q).val else b
      let time (r : ℚ) (f : Set.Icc a b → ℝ) := ⨅ q : Q, score r f q
      have mt (r : ℚ) : Measurable (time r) := by
        apply Measurable.iInf
        intro q
        exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
          measurable_const measurable_const
      have mp (i : Fin m) : Measurable (path i) :=
        measurable_pi_lambda _ fun x => hiid.1 i x x.property
      have locate (i : Fin m) (ω : W) (x : ℝ) (hx : x ∈ Set.Ioc a b) (r : ℚ)
          (hr : L i ω x < r ∧ (r:ℝ) < Function.leftLim (L i ω) x) :
          time r (path i ω) = x := by
        have hb₁ : BddBelow (L i ω '' Set.Icc a b) := by
          refine ⟨L i ω b, ?_⟩
          rintro _ ⟨z,hz,rfl⟩
          exact hanti i ω hz ⟨hab.le,le_rfl⟩ hz.2
        have hb₂ : BddAbove (L i ω '' Set.Icc a b) := by
          refine ⟨L i ω a, ?_⟩
          rintro _ ⟨z,hz,rfl⟩
          exact hanti i ω ⟨le_rfl,hab.le⟩ hz hz.1
        obtain ⟨g,hg,he⟩ := (hanti i ω).exists_antitone_extension hb₁ hb₂
        have eq : g =ᶠ[nhdsWithin x (Set.Iio x)] L i ω := by
          filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with z hz ha
          exact (he ⟨ha.le,(show z < x from hz).le.trans hx.2⟩).symm
        have hl := leftLim_eq_of_tendsto ((hg.tendsto_leftLim x).congr' eq)
        have lower (q : Q) : x ≤ score r (path i ω) q := by
          dsimp only [score]
          split_ifs with h
          · by_contra! hq
            have hh := hg.leftLim_le hq
            rw [← hl, ← he (point q).property] at hh
            exact (hr.2.trans_le hh).not_ge (le_of_lt h)
          · exact hx.2
        have bound := (show BddBelow (Set.range (score r (path i ω))) from
          ⟨x,Set.forall_mem_range.mpr lower⟩)
        apply le_antisymm _ (le_ciInf lower)
        by_contra! bad
        have tb : time r (path i ω) ≤ b := by
          refine (ciInf_le bound (⟨q₀,hq₀,hq₁⟩ : Q)).trans ?_
          simp only [score]
          split_ifs
          · exact hq₁.le
          · exact le_rfl
        obtain ⟨q,hxq,hqt⟩ := exists_rat_btwn bad
        let k : Q := ⟨q,hx.1.trans hxq,hqt.trans_le tb⟩
        have less : path i ω (point k) < r :=
          (hanti i ω ⟨hx.1.le,hx.2⟩ (point k).property hxq.le).trans_lt hr.1
        have hk := ciInf_le bound k
        rw [show score r (path i ω) k = (q:ℝ) by simp [score,less,point,k]] at hk
        exact hqt.not_ge hk
      have pair (i j : Fin m) (r s : ℚ) : ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc a b, i ≠ j →
          time r (path i ω) = x → time s (path j ω) = x → ¬ 0 < jump (L i ω) x := by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ _ _ hn => (hn hij).elim
        let X := time r ∘ path i
        let Y := time s ∘ path j
        have hX : Measurable X := (mt r).comp (mp i)
        have hY : Measurable Y := (mt s).comp (mp j)
        have hind : IndepFun X Y P := (hiid.2.1.indepFun hij).comp (mt r) (mt s)
        let ν := P.map Y
        let A : Set ℝ := {x | 0 < ν {x}}
        have hc : A.Countable := by
          simpa [A] using (Measure.countable_meas_level_set_pos (μ := ν) (measurable_id : Measurable (id : ℝ → ℝ)))
        have hgood : ∀ᵐ ω ∂P, ∀ x ∈ A, x ∈ Set.Ioc a b → ¬ 0 < jump (L i ω) x := by
          apply (ae_ball_iff hc).2
          intro x _
          by_cases hx : x ∈ Set.Ioc a b
          · have h : ∀ᵐ ω ∂P, ¬ 0 < jump (L i ω) x := by
              simpa only [ae_iff,not_not] using hjump i x hx
            exact h.mono fun _ h _ => h
          · exact Eventually.of_forall fun _ h => (hx h).elim
        let good (z : ℝ × ℝ) := z.1 ≠ z.2 ∨ z.1 ∈ A
        have mg : MeasurableSet {z | good z} :=
          (measurableSet_eq_fun measurable_fst measurable_snd).compl.union
            (measurable_fst hc.measurableSet)
        have prod : ∀ᵐ z ∂(P.map X).prod ν, good z := by
          apply (Measure.ae_prod_iff_ae_ae mg).2
          apply Eventually.of_forall
          intro x
          by_cases hx : x ∈ A
          · exact Eventually.of_forall fun _ => Or.inr hx
          · have hz : ν {x} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hx)
            have hn : ∀ᵐ y ∂ν, y ∉ ({x} : Set ℝ) := by
              simpa [ae_iff] using hz
            exact hn.mono fun y hy => Or.inl fun e => hy (Set.mem_singleton_iff.mpr e.symm)
        rw [← hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable] at prod
        have diag := ae_of_ae_map (hX.prodMk hY).aemeasurable prod
        filter_upwards [diag,hgood] with ω hd hg
        intro x hx _ ex ey
        change X ω = x at ex
        change Y ω = x at ey
        change X ω ≠ Y ω ∨ X ω ∈ A at hd
        rw [ex,ey] at hd
        exact hg x (hd.resolve_left (fun h => h rfl)) hx
      have allPair : ∀ᵐ ω ∂P, ∀ i j r s, ∀ x ∈ Set.Ioc a b, i ≠ j →
          time r (path i ω) = x → time s (path j ω) = x → ¬ 0 < jump (L i ω) x := by
        simpa only [ae_all_iff] using pair
      filter_upwards [allPair,hbd] with ω h hb
      intro x hx
      apply reduce ω hb x hx
      intro i j hi hj
      by_contra hn
      obtain ⟨r,hr⟩ := rationalWitness i ω x hi
      obtain ⟨s,hs⟩ := rationalWitness j ω x hj
      exact h i j r s x hx hn (locate i ω x hx r hr) (locate j ω x hx s hs) hi
    have hbd : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Λ, 0 ≤ L i ω x ∧ L i ω x ≤ B := by
      filter_upwards [hnonneg,h5] with ω h h' i x hx
      exact ⟨h i x hx,(h' i).1 x hx⟩
    have hj := jumpBound (n+1) (by omega) a b hab B L hiid hanti hrc hbd hjump
    have hexch : IsExchangeable P Λ L := by
      refine ⟨hiid.1, fun σ => ?_⟩
      let f (i : Fin (n+1)) (ω : W) (x : Λ) := L i ω x
      have hm (i) : AEMeasurable (f i) P := (measurable_pi_lambda _ fun (x : Λ) => hiid.1 i x.1 x.2).aemeasurable
      have hi : iIndepFun f P := hiid.2.1
      have hp := iIndepFun.precomp σ.injective hi
      change P.map (fun ω i => f (σ i) ω) = P.map (fun ω i => f i ω)
      rw [hp.map_fun_eq_pi_map (fun i => hm (σ i)), hi.map_fun_eq_pi_map hm]
      congr 1
      funext i
      exact (hiid.2.2 (σ i) i).map_eq
    have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
        (hS : S = {x ∈ Λ | f x ≤ τ}) (hne : S.Nonempty) : sInf S ∈ S := by
      have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ τ}).1
      have bd := hΛ.bddBelow.mono sub
      have hcl := csInf_mem_closure hne bd
      have hx := (closure_minimal sub hΛ.isClosed) hcl
      have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
        fun x h => ⟨sub h, csInf_le bd h⟩)
      nth_rw 1 [hS]
      exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ τ}).2)⟩
    let full (ω : W) := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ τ ∨ x = b}
    let t (ω : W) := sInf (full ω)
    have subΛ (ω) : full ω ⊆ Λ := fun _ h => h.1
    have hne (ω) : (full ω).Nonempty := ⟨b,⟨hab.le,le_rfl⟩,Or.inr rfl⟩
    have ht (ω) : t ω ∈ Λ :=
      closure_minimal (subΛ ω) hΛ.isClosed (csInf_mem_closure (hne ω) (hΛ.bddBelow.mono (subΛ ω)))
    have hmin (ω) : t ω ∈ full ω := by
      by_cases e : t ω = b
      · exact ⟨ht ω,Or.inr e⟩
      let A := {x ∈ Λ | empRisk (fun i => L i ω) x ≤ τ}
      have sub : A ⊆ full ω := fun _ h => ⟨h.1,Or.inl h.2⟩
      have ha : A.Nonempty := by
        by_contra hh
        apply e
        apply le_antisymm (ht ω).2 (le_csInf (hne ω) ?_)
        intro x hx
        exact (hx.2.resolve_left (fun h => hh ⟨x,hx.1,h⟩)).ge
      have heq : t ω = sInf A := by
        apply le_antisymm (le_csInf ha fun x hx => csInf_le (hΛ.bddBelow.mono (subΛ ω)) (sub hx))
        apply le_csInf (hne ω)
        intro x hx
        obtain hh | rfl := hx.2
        · exact csInf_le (hΛ.bddBelow.mono (sub.trans (subΛ ω))) ⟨hx.1,hh⟩
        · obtain ⟨y,hy⟩ := ha
          exact (csInf_le (hΛ.bddBelow.mono (sub.trans (subΛ ω))) hy).trans hy.1.2
      have hrcF : IsRightContOn Λ (empRisk (fun i => L i ω)) := by
        intro x hx
        apply ContinuousWithinAt.div_const
        exact tendsto_finsetSum _ (fun i _ => (hrc i ω x hx).tendsto)
      rw [heq]
      exact sub (attain _ hrcF A rfl ha)
    have hdet (ω) (hb : ∀ i, LossBounds Λ B α (L i ω))
        (h0 : ∀ i, ∀ x ∈ Λ, 0 ≤ L i ω x) :
        L (Fin.last n) ω (t ω) ≤ L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω)) := by
      let S := {x ∈ Λ | (n:ℝ)/(n+1)*empRisk (fun i : Fin n => L i.castSucc ω) x + B/(n+1) ≤ α}
      change L _ _ _ ≤ L _ _ (infOrMax Λ S)
      unfold infOrMax
      split_ifs with hs
      · have sub : S ⊆ Λ := fun _ h => h.1
        have bd := hΛ.bddBelow.mono sub
        have hmem := closure_minimal sub hΛ.isClosed (csInf_mem_closure hs bd)
        apply hanti _ _ hmem (ht ω)
        rcases (hmin ω).2 with hh | e
        · apply csInf_le bd
          exact ⟨ht ω, (hbudget ω hb h0 _ (ht ω)).trans (by dsimp [τ] at hh; linarith)⟩
        · rw [e]; exact hmem.2
      · apply hanti _ _ (hΛ.sSup_mem hΛne) (ht ω)
        rcases (hmin ω).2 with hh | e
        · exact False.elim (hs ⟨t ω, ht ω, (hbudget ω hb h0 _ (ht ω)).trans
            (by dsimp [τ] at hh; linarith)⟩)
        · rw [hbtop, e]
    have hlow (ω) (hb : ∀ i, ∀ x ∈ Λ, 0 ≤ L i ω x ∧ L i ω x ≤ B)
        (he : ∀ i, α ≤ L i ω a)
        (hjω : ∀ x ∈ Set.Ioc a b, jump (empRisk fun i => L i ω) x ≤ B / (n+1:ℕ)) :
        γ ≤ empRisk (fun i => L i ω) (t ω) := by
      let R := empRisk (fun i => L i ω)
      have avg (x : ℝ) (c : ℝ) (h : ∀ i, c ≤ L i ω x) : c ≤ R x := by
        apply (le_div_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
        simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      by_cases e : t ω = a
      · rw [e]; exact hγ.trans (avg a α he)
      have hx : t ω ∈ Set.Ioc a b := ⟨lt_of_le_of_ne (ht ω).1 (Ne.symm e),(ht ω).2⟩
      have anti : AntitoneOn R Λ := fun x hx y hy h => div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => hanti i ω hx hy h) (by positivity)
      obtain ⟨g,hg,heq⟩ := anti.exists_antitone_extension
        (show BddBelow (R '' Λ) from ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact avg x 0 fun i => (hb i x hx).1⟩)
        (show BddAbove (R '' Λ) from ⟨B,by
          rintro _ ⟨x,hx,rfl⟩
          apply (div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).2
          simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i x hx).2)⟩)
      have ev : ∀ᶠ y in nhdsWithin (t ω) (Set.Iio (t ω)), y ∈ Λ ∧ y < t ω := by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx.1)] with y hy hy'
        exact ⟨⟨hy'.le,(show y < t ω from hy).le.trans hx.2⟩,hy⟩
      have H := (hg.tendsto_leftLim (t ω)).congr' (ev.mono fun y hy => (heq hy.1).symm)
      have hleft : τ ≤ Function.leftLim R (t ω) := by
        rw [leftLim_eq_of_tendsto H]
        apply le_of_tendsto_of_tendsto tendsto_const_nhds H
        filter_upwards [ev] with y hy
        exact le_of_not_ge fun h => hy.2.not_ge (csInf_le (hΛ.bddBelow.mono (subΛ ω)) (show y ∈ full ω from ⟨hy.1,Or.inl h⟩))
      have hj' := hjω _ hx
      change Function.leftLim R (t ω) - R (t ω) ≤ _ at hj'
      push_cast at hj'
      change γ ≤ R (t ω)
      dsimp only [τ] at hleft
      dsimp only [γ]
      linarith [show 2*B / (n+1) = 2*(B/(n+1)) by ring]
    have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
    let top : Λ := ⟨sSup Λ, htop⟩
    let d (q : ℚ) : Λ :=
      if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
        ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
      else
        top
    have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
        x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
      have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
      have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
      have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
      rw [hd_eq]
      exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
    let Φ (i : Fin (n + 1)) (z : Fin (n + 1) → Λ → ℝ) : ENNReal :=
      ⨅ q : ℚ,
        if (∑ j : Fin (n + 1), z j (d q)) / ((n + 1 : ℕ) : ℝ) ≤ τ then
          ENNReal.ofReal (B - z i (d q))
        else
          ENNReal.ofReal (B - z i top)
    have hmeas_eval (j : Fin (n + 1)) (x : Λ) :
        Measurable fun z : Fin (n + 1) → Λ → ℝ => z j x :=
      (measurable_pi_apply x).comp (measurable_pi_apply j)
    have hmeas_Φ (i : Fin (n + 1)) : Measurable (Φ i) := by
      refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
      · exact measurableSet_le
          ((Finset.univ.measurable_sum fun j _ => hmeas_eval j (d q)).div_const _)
          measurable_const
      · exact (measurable_const.sub (hmeas_eval i (d q))).ennreal_ofReal
      · exact (measurable_const.sub (hmeas_eval i top)).ennreal_ofReal
    let Z_map (ω : W) : Fin (n + 1) → Λ → ℝ := fun j (x : Λ) => L j ω x
    have hmeas_Z : Measurable Z_map :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 j x.1 x.2
    have hmeas_Z_perm (σ : Equiv.Perm (Fin (n + 1))) :
        Measurable (fun ω j (x : Λ) => L (σ j) ω x) :=
      measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun x => hexch.1 (σ j) x.1 x.2
    have hΦ_eq (ω : W) (hb : ∀ j, LossBounds Λ B α (L j ω)) (i : Fin (n + 1)) :
        Φ i (Z_map ω) = ENNReal.ofReal (B - L i ω (t ω)) := by
      have hm := hmin ω
      refine le_antisymm ?_ ?_
      · by_cases e : t ω = b
        · obtain ⟨q,hq,_⟩ := exists_rat_btwn (show b < b+1 by linarith)
          have hd := hd_sandwich (show b ∈ Λ from ⟨hab.le,le_rfl⟩) hq.le
          have ed : (d q : ℝ) = b := le_antisymm (d q).2.2 hd.1
          unfold Φ
          refine (iInf_le _ q).trans ?_
          split_ifs <;> simp [Z_map,ed,top,hbtop,e]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        let x := t ω
        obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc i ω x hm.1) _ hε'
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+δ by linarith)
        have hd := hd_sandwich hm.1 hq.le
        have hdist : dist (d q : ℝ) x < δ := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]; linarith [hd.2]
        have hv := H ⟨(d q).2,hd.1⟩ hdist
        rw [Real.dist_eq, abs_lt] at hv
        have hf : (∑ j, Z_map ω j (d q)) / ((n+1:ℕ):ℝ) ≤ τ :=
          (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hanti j ω hm.1 (d q).2 hd.1) (by positivity)).trans (hm.2.resolve_right e)
        unfold Φ
        refine (iInf_le _ q).trans ?_
        rw [if_pos hf]
        calc
          _ ≤ ENNReal.ofReal ((B - L i ω x) + (ε:ℝ)) := ENNReal.ofReal_le_ofReal (by change B - L i ω (d q) ≤ _; linarith [hv.1])
          _ ≤ _ := by simpa [x] using ENNReal.ofReal_add_le (p := B-L i ω x) (q := (ε:ℝ))
      · apply le_iInf
        intro q
        split_ifs with hf
        · apply ENNReal.ofReal_le_ofReal
          exact sub_le_sub_left (hanti i ω hm.1 (d q).2 (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : full ω ⊆ Λ)) ⟨(d q).2,Or.inl hf⟩)) B
        · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti i ω hm.1 htop (le_csSup hΛ.bddAbove hm.1)) B)
    let D (i : Fin (n+1)) := ∫⁻ ω, Φ i (Z_map ω) ∂P
    have heq (i : Fin (n+1)) : D i = D (Fin.last n) := by
      let σ := Equiv.swap (Fin.last n) i
      have hs (ω : W) : Φ (Fin.last n) (fun j x => L (σ j) ω x) = Φ i (Z_map ω) := by
        unfold Φ
        congr 1
        funext q
        simp only [Z_map, σ, Equiv.swap_apply_left]
        rw [Equiv.sum_comp (Equiv.swap (Fin.last n) i) (fun j => L j ω (d q))]
      unfold D
      simp_rw [← hs]
      rw [← lintegral_map (hmeas_Φ _) (hmeas_Z_perm σ), hexch.2 σ, lintegral_map (hmeas_Φ _) hmeas_Z]
    let k : ENNReal := (n+1:ℕ)
    let c := ENNReal.ofReal (B-γ)
    have hsum : ∀ᵐ ω ∂P, ∑ i, Φ i (Z_map ω) ≤ k*c := by
      filter_upwards [h5,hbd,hend,hj] with ω hb hb' he hjω
      simp_rw [hΦ_eq ω hb]
      have H := (le_div_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))).1 (hlow ω hb' he hjω)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 ((hb i).1 _ (ht ω)))]
      have R : ∑ i, (B - L i ω (t ω)) ≤ ((n+1:ℕ):ℝ)*(B-γ) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      simpa only [k,c, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ ((n+1:ℕ):ℝ))] using ENNReal.ofReal_le_ofReal R
    have H := lintegral_mono_ae hsum
    rw [lintegral_const, measure_univ, mul_one, lintegral_finsetSum Finset.univ (f := fun i ω => Φ i (Z_map ω)) (fun i _ => (hmeas_Φ i).comp hmeas_Z)] at H
    change ∑ i, D i ≤ k*c at H
    have H' : D (Fin.last n) ≤ c := by
      apply (ENNReal.mul_le_mul_iff_right (a := k) (by simp [k]) (by simp [k])).1
      simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, k] using H
    let X (ω : W) := L (Fin.last n) ω (lhat Λ B α (fun i : Fin n => L i.castSucc ω))
    have HH : (∫⁻ ω, ENNReal.ofReal (B-X ω) ∂P) ≤ c := by
      refine (lintegral_mono_ae ?_).trans H'
      filter_upwards [h5,hnonneg] with ω hb h0
      change ENNReal.ofReal _ ≤ Φ _ (Z_map ω)
      rw [hΦ_eq ω hb]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hdet ω hb h0) B)
    have HH' := EReal.coe_ennreal_le_coe_ennreal_iff.2 HH
    dsimp only [c] at HH'
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast sub_nonneg.mpr (hγ.trans hαB.le))] at HH'
    unfold upperExp
    calc
      _ = (B:EReal) - ((B-γ:ℝ):EReal) := by simp [← EReal.coe_sub,γ,Nat.cast_add]
      _ ≤ _ := EReal.sub_le_sub le_rfl HH'
  have h5 := bdR.mono (fun w h i => (h i).1)
  have h0 := bdR.mono (fun w h i => (h i).2)
  constructor
  · have H := upper R n hn Λ hΛ hΛne B α hαB L hexch (fun i w => hanti _) (fun i w => hrc _) h5
    change upperExp R B (fun w => L (Fin.last n) w (T (Y w))) ≤ _ at H
    rw [eY, EReal.coe_le_coe_iff] at H
    change upperExp P B (fun ω => ℓ (X ω (Fin.last n)) (T (X ω))) ≤ ((α+B*Δ : ℝ) : EReal)
    rw [eX,EReal.coe_le_coe_iff]
    linarith [compare N M hCν hCμ]
  · intro a b hab hΛeq hj he
    have hi : IsIID R (Set.Icc a b) L := hΛeq ▸ iid
    have H := lower R n hn a b hab B α hαB L hi
      (hΛeq ▸ (show ∀ i w, AntitoneOn (L i w) Λ from fun i w => hanti _))
      (hΛeq ▸ (show ∀ i w, IsRightContOn Λ (L i w) from fun i w => hrc _))
      (hΛeq ▸ h5) (hΛeq ▸ h0)
      (fun i x hx => (measurePreserving_eval (fun _ : Fin (n+1) => P) i).quasiMeasurePreserving.preimage_null (hj x hx))
      (ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin (n+1) => P) i).quasiMeasurePreserving.ae he)
    rw [← hΛeq] at H
    change _ ≤ upperExp R B (fun w => L (Fin.last n) w (T (Y w))) at H
    rw [eY,EReal.coe_le_coe_iff] at H
    change ((α - B*(2/(n+1)+Δ) : ℝ) : EReal) ≤ upperExp P B (fun ω => ℓ (X ω (Fin.last n)) (T (X ω)))
    rw [eX,EReal.coe_le_coe_iff]
    push_cast at H ⊢
    linarith [compare M N hCμ hCν, show B*(2/((n:ℝ)+1)+Δ) = 2*B/(n+1)+B*Δ by ring]

end ConformalRiskControl
