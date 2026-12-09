-- Prove2me | solution 1 for Noba2021.Bridges.firstMarkCoordinateExpectationOnProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T22:06:29.643576+00:00
-- url     : https://prove2.me/submissions/12bcb54b-54fa-4aba-b2e0-4a4a7f60a497

import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_86.hex_f1.Thm_Noba2021_Bridges_firstMarkCoordinateValueOnSplitPath
import Theorems.hex_02.hex_0d.Thm_Noba2021_Bridges_independentFirstMarkJointTransfer
import Theorems.hex_fa.hex_3c.Thm_Noba2021_Bridges_diffuseMarkAvoidsExitClock
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0 → ℝ) (J : Ξ → ℝ≥0 → ℝ) (T L : Ξ → ℝ)
    (hYm : Measurable Y) (hTm : AEMeasurable T R) (hLm : AEMeasurable L R)
    (hLaw : R.map (fun ω => (T ω,L ω))=ρ.prod μ)
    (hZ : ∀ᵐ w ∂P.prod R,
      let s := (T w.2).toNNReal
      IsCadlag (Y w.1) ∧ IsCadlag (fun t => Y w.1 t+J w.2 t) ∧
      Y w.1 0+J w.2 0=0 ∧ 0 < T w.2 ∧ L w.2=J w.2 s ∧ 0 < L w.2 ∧
      (∀ t < s,J w.2 t=0) ∧
      (∀ t l : ℝ, 0 < t →
        Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] t) (𝓝 l) →
          Y w.1 t.toNNReal ≤ l) ∧
      Tendsto (fun u : ℝ => if u < 0 then 0 else Y w.1 u.toNNReal) (𝓝[<] (s:ℝ)) (𝓝 (Y w.1 s)))
    (q a x : ℝ) (hq : 0 < q) (i : Bool) (p : ℝ → ℝ) (hp : Measurable p)
    (G : (ℝ≥0 → ℝ) → WithTop ℝ≥0)
    (hG : ∀ y : ℝ≥0 → ℝ, IsCadlag y → y 0=0 →
      let P (x : ℝ) := if x < 0 then 0 else y x.toNNReal
      (G y : ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
        {s : ℝ | 0 < s ∧ Function.leftLim P s < P s}))
    (V : (ℝ≥0 → ℝ) → ℝ)
    (hV : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) →
      let u := firstAbove (fun t (_ : Unit) => x+y t) a ()
      let d := firstBelow (fun t (_ : Unit) => x+y t) 0 ()
      let τ := G y
      let K := if i then (if u < d then disc q u else 0)
               else (if d < u then disc q d else 0)
      V y = (if min u d < τ then K else 0)+
        (if τ ≤ min u d then disc q τ else 0)*p (x+y (τ.untopD 0)))
    (U D : Ω → WithTop ℝ≥0) (hU : Measurable U) (hD : Measurable D)
    (hUD : ∀ᵐ w ∂P, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 ())
    (E : (ℝ≥0 → ℝ)×ℝ≥0 → ℝ) (hEm : Measurable E)
    (hE : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) → ∀ t,E (y,t)=y t) :
    let head (w : Ω) := if i then U w else D w
    let other (w : Ω) := if i then D w else U w
    let f (z : Ω×(ℝ×ℝ)) := if head z.1 < other z.1 ∧ head z.1≠⊤ ∧
        (↑((head z.1).untopD 0):ℝ) < z.2.1 then disc q (head z.1) else 0
    let K (z : Ω×(ℝ×ℝ)) := if 0 ≤ z.2.1 ∧
        (z.2.1.toNNReal:WithTop ℝ≥0) < min (U z.1) (D z.1)
      then Real.exp (-q*z.2.1)*p (x+E (Y z.1,z.2.1.toNNReal)+z.2.2) else 0
    (∫ w : Ω×Ξ,V (fun t => Y w.1 t+J w.2 t) ∂P.prod R) =
      ∫ z : Ω×(ℝ×ℝ),f z+K z ∂P.prod (ρ.prod μ) := by
  let head (w : Ω) := if i then U w else D w
  let other (w : Ω) := if i then D w else U w
  let f (z : Ω×(ℝ×ℝ)) := if head z.1 < other z.1 ∧ head z.1≠⊤ ∧
      (↑((head z.1).untopD 0):ℝ) < z.2.1 then disc q (head z.1) else 0
  let K (z : Ω×(ℝ×ℝ)) := if 0 ≤ z.2.1 ∧
      (z.2.1.toNNReal:WithTop ℝ≥0) < min (U z.1) (D z.1)
    then Real.exp (-q*z.2.1)*p (x+E (Y z.1,z.2.1.toNNReal)+z.2.2) else 0
  have mh : Measurable head := by cases i <;> first | exact hU | exact hD
  have mo : Measurable other := by cases i <;> first | exact hD | exact hU
  have hm : Measurable (fun ω => min (U ω) (D ω)) := hU.min hD
  let C (ω : Ω) : ℝ := NNReal.toReal (WithTop.untopD (0:ℝ≥0) (min (U ω) (D ω)))
  have hC : Measurable C := measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD _).comp hm)
  have hNT := Noba2021.Bridges.diffuseMarkAvoidsExitClock P R ρ μ T L hTm hLm hLaw C hC
  have hf : Measurable f := by
    have H : Measurable (fun z : Ω×(ℝ×ℝ) => head z.1) := mh.comp measurable_fst
    have H' : Measurable (fun z : Ω×(ℝ×ℝ) => other z.1) := mo.comp measurable_fst
    have H₀ : Measurable (fun z : Ω×(ℝ×ℝ) => NNReal.toReal ((head z.1).untopD (0:ℝ≥0))) :=
      measurable_coe_nnreal_real.comp ((WithTop.measurable_untopD (0:ℝ≥0)).comp H)
    exact Measurable.ite ((measurableSet_lt H H').inter
      ((H (measurableSet_singleton (⊤:WithTop ℝ≥0))).compl.inter (measurableSet_lt H₀ (measurable_fst.comp measurable_snd))))
      ((Noba2021.Bridges.discountContinuous q hq).measurable.comp H) measurable_const
  have hK : Measurable K := by
    have ht : Measurable (fun z : Ω×(ℝ×ℝ) => z.2.1) := measurable_fst.comp measurable_snd
    have he := hEm.comp ((hYm.comp measurable_fst).prodMk ht.real_toNNReal)
    exact Measurable.ite ((measurableSet_le measurable_const ht).inter
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp ht.real_toNNReal) (hm.comp measurable_fst)))
      (((measurable_const.mul ht).exp).mul (hp.comp
        ((measurable_const.add he).add (measurable_snd.comp measurable_snd)))) measurable_const
  let H (z : Ω×(ℝ×ℝ)) := f z+K z
  have he : (fun w : Ω×Ξ => V (fun t => Y w.1 t+J w.2 t)) =ᵐ[P.prod R]
      (fun w => H (w.1,(T w.2,L w.2))) := by
    filter_upwards [hZ,hNT,Measure.quasiMeasurePreserving_fst.ae hUD] with w h hw hU'
    let s := (T w.2).toNNReal
    obtain ⟨hy,hz,h0,ht,hL,hj,hBefore,hNo,hAt⟩ := h
    have hs : 0 < s := Real.toNNReal_pos.mpr ht
    have hst : (s:ℝ)=T w.2 := Real.coe_toNNReal _ ht.le
    have hD' : (s:WithTop ℝ≥0)≠min (U w.1) (D w.1) := by
      intro hh
      apply hw
      rw [← hst]
      unfold C
      rw [← hh,WithTop.untopD_coe]
    have HH := Noba2021.Bridges.firstMarkCoordinateValueOnSplitPath (Y w.1) (J w.2) s hs hy hz h0 hBefore
      (hL ▸ hj) hNo hAt q a x i p G hG V hV
    dsimp only at HH
    rw [← hU'.1,← hU'.2] at HH
    have hDisc : disc q (s:WithTop ℝ≥0)=Real.exp (-q*T w.2) := by unfold disc; rw [if_neg WithTop.coe_ne_top,WithTop.untopD_coe,hst]
    rw [HH,hDisc,← hL]
    have hR : E (Y w.1,s)=Y w.1 s := hE _ (fun t => (hy t).1) _
    unfold H f K
    dsimp only
    change _ = (if _ then _ else _)+(if 0 ≤ T w.2 ∧ (s:WithTop ℝ≥0) < min (U w.1) (D w.1) then Real.exp (-q*T w.2)*p (x+E (Y w.1,s)+L w.2) else 0)
    rw [hR]
    congr 1
    · have hComp (u v : WithTop ℝ≥0) :
          (if min u v < (s:WithTop ℝ≥0) then (if u < v then disc q u else 0) else 0) =
          (if u < v ∧ u≠⊤ ∧ (↑(u.untopD 0):ℝ) < T w.2 then disc q u else 0) := by
        by_cases huv : u < v
        · rw [if_pos huv,min_eq_left huv.le]
          obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt huv)
          have hu₀ : u.untopD 0=t := by rw [← ht',WithTop.untopD_coe]
          rw [hu₀]
          have he : u < (s:WithTop ℝ≥0) ↔ (t:ℝ) < T w.2 := by
            rw [← ht',WithTop.coe_lt_coe,← hst]
            exact_mod_cast (Iff.rfl : t < s ↔ t < s)
          by_cases h : u < (s:WithTop ℝ≥0)
          · rw [if_pos h,if_pos ⟨huv,ne_top_of_lt huv,he.mp h⟩]
          · rw [if_neg h,if_neg (fun H => h (he.mpr H.2.2))]
        · have hz : ¬(u < v ∧ u≠⊤ ∧ (↑(u.untopD 0):ℝ) < T w.2) := fun H => huv H.1
          rw [if_neg huv,if_neg hz]
          split_ifs <;> rfl
      cases i
      · have hh := hComp (D w.1) (U w.1)
        rw [min_comm (D w.1) (U w.1)] at hh
        simpa only [head,other,Bool.false_eq_true,if_false] using hh
      · simpa only [head,other,if_true] using hComp (U w.1) (D w.1)
    · have heq : ((s:WithTop ℝ≥0) ≤ min (U w.1) (D w.1)) ↔
          ((s:WithTop ℝ≥0) < min (U w.1) (D w.1)) := ⟨fun h => lt_of_le_of_ne h hD',le_of_lt⟩
      have hTest : (0 ≤ T w.2 ∧ ((T w.2).toNNReal:WithTop ℝ≥0) < min (U w.1) (D w.1)) ↔
          (s:WithTop ℝ≥0) ≤ min (U w.1) (D w.1) := by
        simpa only [s,ht.le,true_and] using heq.symm
      by_cases h : (s:WithTop ℝ≥0) ≤ min (U w.1) (D w.1)
      · rw [if_pos h,if_pos (hTest.mpr h)]
      · rw [if_neg h,if_neg (fun H => h (hTest.mp H))]
  rw [integral_congr_ae he]
  exact Noba2021.Bridges.independentFirstMarkJointTransfer P R T L hTm hLm ρ μ hLaw H (hf.add hK)
