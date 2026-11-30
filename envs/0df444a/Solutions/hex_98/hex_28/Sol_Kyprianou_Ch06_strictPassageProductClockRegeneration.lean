-- Prove2me | solution 1 for Kyprianou.Ch06.strictPassageProductClockRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:50:17.59074+00:00
-- url     : https://prove2.me/submissions/623a9610-5e29-474b-9e59-06b5abac051a

import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_ec.hex_79.Thm_Kyprianou_Ch06_strictPassagePrefixSupremumSplit
import Theorems.hex_c2.hex_aa.Thm_Kyprianou_Ch06_expClockResidualRewardFactorisation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Regeneration of the supremum reward at a strict passage under a stopped product law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : ∀ t, Measurable (X t))
    (hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (p beta x : ℝ) (hp : 0 < p)
    (tau : Omega → WithTop NNReal)
    (htau : Measurable tau)
    (hpass : ∀ w, tau w = sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ x < X u w}))
    (U : Omega → NNReal × ℝ) (hU : Measurable U)
    (hUeq : ∀ w, tau w ≠ ⊤ →
      U w = ((tau w).untopD 0,X ((tau w).untopD 0) w))
    (V : Omega → NNReal → ℝ) (hV : Measurable V)
    (hVeq : ∀ᵐ w ∂P, ∀ u, V w u =
      X ((tau w).untopD 0 + u) w - X ((tau w).untopD 0) w)
    (hJoint : let m := P.restrict {w | tau w ≠ ⊤}
      Measure.map (fun w => (U w,V w)) m =
        (Measure.map U m).prod (Measure.map (fun w t => X t w) P)) :
    (∫⁻ z : Omega × ℝ,
      if x < sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)
      then ENNReal.ofReal (Real.exp (-beta * sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)))
      else 0 ∂P.prod (expMeasure p)) =
      (∫⁻ w, if tau w = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-p * (((tau w).untopD (0:NNReal) : NNReal) : ℝ) -
          beta * X ((tau w).untopD 0) w)) ∂P) *
      (∫⁻ z : Omega × ℝ, ENNReal.ofReal (Real.exp
        (-beta * sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)))
        ∂P.prod (expMeasure p)) := by
  classical
  let Q := expMeasure p
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let D := {w | tau w ≠ ⊤}
  have hD : MeasurableSet D := (htau (measurableSet_singleton ⊤)).compl
  let m := P.restrict D
  let path : Omega → NNReal → ℝ := fun w t => X t w
  have hpm : Measurable path := measurable_pi_lambda _ hX
  let n := Measure.map path P
  let a := Measure.map U m
  obtain ⟨S,hS,hSeq⟩ := canonicalPathMeasurablePrefixSupremum
  let R (z : (NNReal → ℝ) × ℝ) :=
    ENNReal.ofReal (Real.exp (-beta * (S (z.2.toNNReal,z.1)).toReal))
  have hR : Measurable R := by fun_prop
  let W (u : NNReal × ℝ) := ENNReal.ofReal (Real.exp (-beta*u.2))
  have hW : Measurable W := by fun_prop
  let H (z : ((NNReal × ℝ) × (NNReal → ℝ)) × ℝ) :=
    if (z.1.1.1:ℝ) ≤ z.2 then W z.1.1 * R (z.1.2,z.2-(z.1.1.1:ℝ)) else 0
  have hH : Measurable H := by
    apply Measurable.ite
    · exact measurableSet_le (by fun_prop) measurable_snd
    · exact (hW.comp (measurable_fst.comp measurable_fst)).mul (hR.comp (by fun_prop))
    · exact measurable_const
  let Z (z : Omega × ℝ) := ((U z.1,V z.1),z.2)
  have hZ : Measurable Z := (hU.prodMk hV).prodMap measurable_id
  have hQpos : ∀ᵐ t ∂Q, 0 ≤ t := by
    rw [ae_iff]
    simp only [not_le]
    change Q (Iio 0) = 0
    change volume.withDensity (exponentialPDF p) (Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hQtie (r : ℝ) : Q {r} = 0 := by
    change volume.withDensity (exponentialPDF p) {r} = 0
    rw [withDensity_apply _ (measurableSet_singleton r)]
    simp
  have hTie : ∀ᵐ z ∂P.prod Q, z.2 ≠ (((tau z.1).untopD (0:NNReal) : NNReal) : ℝ) := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_snd
      ((NNReal.continuous_coe.measurable.comp (htau.untopD 0)).comp measurable_fst)).compl)).mpr
    exact Eventually.of_forall fun w => by rw [ae_iff]; simpa using hQtie (((tau w).untopD (0:NNReal) : NNReal):ℝ)
  have hGood : ∀ᵐ z ∂P.prod Q, X 0 z.1 = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s z.1) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s z.1) '' Icc 0 t)) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hpath
  have hPos : ∀ᵐ z ∂P.prod Q, 0 ≤ z.2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae hQpos
  have hShift : ∀ᵐ z ∂P.prod Q, ∀ u, V z.1 u =
      X ((tau z.1).untopD 0 + u) z.1 - X ((tau z.1).untopD 0) z.1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae hVeq
  have hmax (w : Omega) (h0 : X 0 w = 0)
      (hb : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) (t : NNReal) :
      0 ≤ sSup ((fun s => X s w) '' Icc 0 t) := by
    rw [← h0]
    exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hLeft : (∫⁻ z : Omega × ℝ,
      if x < sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)
      then ENNReal.ofReal (Real.exp (-beta * sSup ((fun s => X s z.1) '' Icc 0 z.2.toNNReal)))
      else 0 ∂P.prod Q) =
        ∫⁻ z, (D ×ˢ (univ : Set ℝ)).indicator (fun z => H (Z z)) z ∂P.prod Q := by
    apply lintegral_congr_ae
    filter_upwards [hGood,hPos,hTie,hShift] with z hz hpos htie hv
    obtain ⟨h0,hr,hb⟩ := hz
    let s := (tau z.1).untopD 0
    let t := z.2.toNNReal
    have ht : (t:ℝ) = z.2 := Real.coe_toNNReal _ hpos
    have hne : t ≠ s := by
      intro he
      apply htie
      rw [← ht,he]
    have hsplit := strictPassagePrefixSupremumSplit (fun u => X u z.1) x hr hb
    change (if x < sSup ((fun u => X u z.1) '' Icc 0 t) then _ else 0) = _
    by_cases htop : tau z.1 = ⊤
    · have hnot : ¬ x < sSup ((fun u => X u z.1) '' Icc 0 t) := by
        intro hx
        have hh := hsplit.2.1 t hx
        rw [← hpass z.1,htop] at hh
        exact (not_le_of_gt (WithTop.coe_lt_top t)) hh
      rw [if_neg hnot,indicator_of_notMem (show z ∉ D ×ˢ (univ : Set ℝ) from
        fun hz => hz.1 htop)]
    · have hs : tau z.1 = (s : WithTop NNReal) := by
        cases h : tau z.1 with
        | top => exact (htop h).elim
        | coe r => dsimp [s]; rw [h]; rfl
      have hU' := hUeq z.1 htop
      rw [indicator_of_mem (show z ∈ D ×ˢ (univ : Set ℝ) from ⟨htop,mem_univ _⟩)]
      change _ = H (Z z)
      dsimp only [H,Z]
      rw [hU']
      change _ = if (s:ℝ) ≤ z.2 then _ else 0
      by_cases hst : s < t
      · have hx := hsplit.1 t (by rw [← hpass z.1,hs];exact WithTop.coe_lt_coe.mpr hst)
        rw [if_pos hx,if_pos (by rw [← ht];exact NNReal.coe_le_coe.mpr hst.le)]
        have hsum := (hsplit.2.2 s t (by rw [← hpass z.1,hs]) hst.le).2
        have hV0 : V z.1 0 = 0 := by simp [hv,s]
        have hVr (r : NNReal) : ContinuousWithinAt (V z.1) (Ici r) r := by
          have hf : V z.1 = fun u => X (s+u) z.1 - X s z.1 := funext hv
          rw [hf]
          apply ContinuousWithinAt.sub _ continuousWithinAt_const
          apply (hr (s+r)).comp (continuous_const.add continuous_id).continuousWithinAt
          intro u hu
          change r ≤ u at hu
          exact add_le_add_right hu s
        have hVb (r : NNReal) : BddAbove (V z.1 '' Icc 0 r) := by
          refine ⟨sSup ((fun u => X u z.1) '' Icc 0 (s+r))-X s z.1,?_⟩
          rintro _ ⟨u,hu,rfl⟩
          rw [hv]
          exact sub_le_sub_right (le_csSup (hb (s+r))
            ⟨s+u,⟨zero_le,add_le_add_right hu.2 _⟩,rfl⟩) _
        have hdiff : (z.2-(s:ℝ)).toNNReal = t-s := by
          rw [← ht]
          apply NNReal.coe_injective
          rw [Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le)),NNReal.coe_sub hst.le]
        have he : 0 ≤ sSup (V z.1 '' Icc 0 (t-s)) := by
          rw [← hV0]
          exact le_csSup (hVb _) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
        dsimp only [W,R]
        rw [hdiff,hSeq _ hV0 hVr hVb,ENNReal.toReal_ofReal he,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,hsum]
        congr 2
        have hfun : V z.1 = fun u => X (s+u) z.1 - X s z.1 := funext hv
        rw [hfun]
        ring
      · have hts : t < s := lt_of_le_of_ne (le_of_not_gt hst) hne
        have hnot : ¬ x < sSup ((fun u => X u z.1) '' Icc 0 t) := by
          intro hx
          have hh := hsplit.2.1 t hx
          rw [← hpass z.1,hs] at hh
          exact (not_le_of_gt hts) (WithTop.coe_le_coe.mp hh)
        rw [if_neg hnot,if_neg (by rw [← ht];exact not_le_of_gt (NNReal.coe_lt_coe.mpr hts))]
  rw [hLeft,lintegral_indicator (hD.prod MeasurableSet.univ),← Measure.restrict_prod_eq_prod_univ]
  change (∫⁻ z, H (Z z) ∂m.prod Q) = _
  have hMap : Measure.map Z (m.prod Q) = (a.prod n).prod Q := by
    have hj : Measure.map (fun w => (U w,V w)) m = a.prod n := hJoint
    rw [← hj]
    have hh := Measure.map_prod_map m Q (hU.prodMk hV) (measurable_id (α := ℝ))
    rw [Measure.map_id] at hh
    exact hh.symm
  rw [← lintegral_map hH hZ,hMap]
  have hF := expClockResidualRewardFactorisation a n p hp Prod.fst measurable_fst W hW R hR
  change (∫⁻ z,H z ∂(a.prod n).prod Q) = _ at hF
  rw [hF]
  let hf (u : NNReal × ℝ) : ENNReal := ENNReal.ofReal (Real.exp (-(p*(u.1:ℝ)))) * W u
  have hfm : Measurable hf := (by fun_prop : Measurable (fun u : NNReal × ℝ => ENNReal.ofReal (Real.exp (-(p*(u.1:ℝ)))))).mul hW
  rw [show (∫⁻ u : NNReal × ℝ, ENNReal.ofReal (Real.exp (-(p*(u.1:ℝ)))) * W u ∂a) =
      ∫⁻ w, hf (U w) ∂m from by change (∫⁻ u, hf u ∂Measure.map U m) = _; exact lintegral_map hfm hU]
  have hFirst : (∫⁻ w, hf (U w) ∂m) =
      ∫⁻ w, if tau w = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (-p * (((tau w).untopD (0:NNReal) : NNReal) : ℝ) - beta * X ((tau w).untopD 0) w)) ∂P := by
    rw [← lintegral_indicator hD]
    apply lintegral_congr
    intro w
    by_cases ht : tau w = ⊤
    · simp [D,ht]
    · rw [indicator_of_mem (show w ∈ D from ht),if_neg ht]
      dsimp only [hf,W]
      rw [hUeq w ht,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2 <;> ring
  rw [hFirst]
  congr 1
  rw [show n.prod Q = Measure.map (Prod.map path id) (P.prod Q) from
    by rw [← Measure.map_prod_map P Q hpm measurable_id,Measure.map_id]]
  rw [lintegral_map hR (hpm.prodMap measurable_id)]
  apply lintegral_congr_ae
  filter_upwards [hGood] with z hz
  obtain ⟨h0,hr,hb⟩ := hz
  dsimp only [R,Prod.map,path,id]
  rw [hSeq _ h0 hr hb,ENNReal.toReal_ofReal (hmax _ h0 hb _)]
