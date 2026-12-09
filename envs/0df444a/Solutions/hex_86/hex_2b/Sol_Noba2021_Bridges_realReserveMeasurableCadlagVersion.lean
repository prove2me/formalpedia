-- Prove2me | solution 1 for Noba2021.Bridges.realReserveMeasurableCadlagVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:11:12.460909+00:00
-- url     : https://prove2.me/submissions/0c1aa01a-91f8-4132-81a2-83d6e159122f

import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (π : Policy Ω)
    (hπ : IsPolicy (P:=P) (F:=F) π) (x : ℝ) :
    ∃ Y : Ω×ℝ → ℝ, Measurable Y ∧
      ∀ᵐ ω ∂P, (∀ t≥0,Y (ω,t)=reserve M x π (Real.toNNReal t) ω) ∧
        (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
        (∀ t,∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) := by
  obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let Q (ω : Ω) (t : ℝ≥0) := reserve M x π t ω
  have hQ : Measurable Q := measurable_pi_lambda _ (fun t =>
    (((measurable_const.add (M.adapted t)).sub (hπ.1 t)).add (hπ.2.1 t)).mono (F.le t) le_rfl)
  let Y (p : Ω×ℝ) := if p.2<0 then 0 else E (Q p.1,Real.toNNReal p.2)
  have hY : Measurable Y := Measurable.ite
    (measurableSet_lt measurable_snd measurable_const) measurable_const
    (hEm.comp ((hQ.comp measurable_fst).prodMk measurable_snd.real_toNNReal))
  refine ⟨Y,hY,?_⟩
  filter_upwards [M.levy.cadlag_ae,hπ.2.2] with ω ho hp
  have hQR (t : ℝ≥0) : ContinuousWithinAt (Q ω) (Ici t) t :=
    ((continuousWithinAt_const.add ((ho t).1)).sub (hp.2.2.2.2.1 t)).add (hp.2.2.2.2.2 t)
  have he (t : ℝ) : Y (ω,t)=if t<0 then 0 else Q ω t.toNNReal := by
    unfold Y
    rw [hE (Q ω) hQR]
  refine ⟨fun t ht => by rw [he,if_neg ht.not_gt],?_⟩
  let X (t : ℝ) := if t<0 then 0 else x+M.X t.toNNReal ω
  have hX := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) ho x 1 (by norm_num)
  obtain ⟨A,hA0,hA,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ hp.1 hp.2.2.1 hp.2.2.2.2.1
  obtain ⟨B,hB0,hB,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  have hEq : (fun t => Y (ω,t))=fun t => X t-A t+B t := by
    funext t
    rw [he]
    by_cases h : t<0
    · simp [X,h,hA0 _ h,hB0 _ h]
    · have hNon : 0≤t := le_of_not_gt h
      have hA' := hA (Real.toNNReal t)
      have hB' := hB (Real.toNNReal t)
      rw [Real.coe_toNNReal _ hNon] at hA' hB'
      simp only [X,h,if_false,Q,reserve,hA',hB']
  rw [hEq]
  refine ⟨fun t => ((hX.rc t).sub (A.right_continuous t)).add (B.right_continuous t),?_⟩
  intro t
  obtain ⟨l,hl⟩ := hX.ll t
  refine ⟨l-Function.leftLim A t+Function.leftLim B t,?_⟩
  exact (hl.sub (A.mono.tendsto_leftLim t)).add (B.mono.tendsto_leftLim t)
