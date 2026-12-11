-- Prove2me | solution 1 for Mata2024.Bridges.stoppedUpperKilledRewardBalance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:09.928335+00:00
-- url     : https://prove2.me/submissions/4939a4fd-51ee-4529-835c-3cfe7270fc3b

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b7.hex_42.Thm_Mata2024_Bridges_boundedRawUpperReward
import Theorems.hex_dc.hex_94.Thm_Mata2024_Bridges_upperAdaptedStoppedData
import Theorems.hex_b2.hex_56.Thm_Mata2024_Bridges_upperKilledRewardStopSplit
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
import Theorems.hex_c5.hex_31.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernelReal
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000


private theorem agreeIte {B : Type} {p q : Prop} {d : Decidable p} {e : Decidable q}
    (h : p ↔ q) (x y : B) : @ite B p d x y = @ite B q e x y := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (h.not.mp hp)]

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α C x : ℝ) (hb : 0 ≤ b) (hα : 0<α) (hC : 0 ≤ C) (hx : x∈Icc 0 b)
    (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    let T := strictBelow (upper M b x) 0
    Hres M α b f x=occupation P α (upper M b x) (fun ω => min (T ω) (τ ω)) f+
      ∫ ω,(if τ ω≤T ω then disc α (τ ω) else 0)*Hres M α b f (upper M b x ((τ ω).untopD 0) ω) ∂P := by
  classical
  dsimp only
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let H := Hres M α b f
  let c := C/α+1
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨G,hmG,hBG,hG⟩ := Mata2024.Bridges.boundedRawUpperReward α b C hα hb hC f hf hB
  obtain ⟨Y,U,T,hYa,hUm,hTm,hData⟩ := Mata2024.Bridges.upperAdaptedStoppedData M b x hx τ hτ
  let s (ω : Ω) := (τ ω).untopD 0
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  let W (ω : Ω) := if τ ω≤T ω then disc α (τ ω) else 0
  let R (ω : Ω) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:ℝ≥0∞) < (min (strictBelow (upper M b x) 0 ω) (τ ω) : ℝ≥0∞)
    then Real.exp (-α*t)*f (upper M b x t.toNNReal ω) else 0
  have eq (z : ℝ) : H z=∫ ω,G (z,X ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have H := hG z (X ω) ho (congrFun M.levy.start_zero ω)
    dsimp only at H
    exact H.symm
  have hsplit : ∀ᵐ ω ∂P,G (x,X ω)=R ω+W ω*G (U ω,V ω) := by
    filter_upwards [M.levy.cadlag_ae,hData] with ω ho hd
    have h0 := congrFun M.levy.start_zero ω
    have hX' := hG x (X ω) ho h0
    have hV := Noba2021.Bridges.cadlagTimeShift (X ω) ho (s ω)
    have hV' := hG (U ω) (V ω) hV.1 hV.2
    have K := Mata2024.Bridges.upperKilledRewardStopSplit (X ω) ho h0 α b x C hα hC f hf hB (τ ω)
    dsimp only at K hX' hV'
    rw [hX',hV']
    have eqT : strictBelow (fun t (_ : Unit) => b-(max (b-x)
        (LevyExtrema.SBA.runSup (X ω) t)-X ω t)) 0 ()=strictBelow (upper M b x) 0 ω := rfl
    by_cases h : τ ω=⊤
    · simp only [R,W,h,disc,if_true,min_top_right,ite_self,zero_mul,add_zero,eqT]
      apply setIntegral_congr_fun measurableSet_Ici
      intro t _
      exact agreeIte (by change _ ↔ (t.toNNReal:ℝ≥0∞) < min (strictBelow (upper M b x) 0 ω:ℝ≥0∞) ⊤; simp only [min_eq_left le_top]) _ _
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
      have H' := hd.2.2 t ht.symm
      change U ω=upper M b x t ω at H'
      rw [H']
      dsimp only [R,W]
      rw [hd.2.1]
      have eqT' : strictBelow (fun t (_ : Unit) => b-(max (b-x)
          (LevyExtrema.SBA.runSup (fun t => M.X t ω) t)-M.X t ω)) 0 ()=strictBelow (upper M b x) 0 ω := rfl
      simp only [X,s,V,eqT',upper,Kyprianou.Ch03.reflectedSup,←ht,WithTop.untopD_coe] at K ⊢
      convert K using 2 <;> try rfl
      all_goals try exact Subsingleton.elim _ _
      all_goals
        apply setIntegral_congr_fun measurableSet_Ici
        intro u hu
        exact agreeIte Iff.rfl _ _
  let K (p : ℝ×(ℝ≥0→ℝ)) := G p/c
  have hmK : Measurable K := hmG.div_const c
  have hBK (p : ℝ×(ℝ≥0→ℝ)) : |K p|≤1 := by
    rw [show K p=G p/c from rfl,abs_div,abs_of_pos hc,div_le_one hc]
    exact (by simpa only [Real.norm_eq_abs] using hBG p : |G p|≤C/α).trans (by dsimp [c]; linarith)
  have he := Noba2021.Bridges.stoppedStateFutureDiscountedKernelReal N τ T hτ hTm U hUm K hmK hBK α hα
  change (∫ ω,W ω*K (U ω,V ω) ∂P) =
    ∫ ω,W ω*(∫ u,K (U ω,X u) ∂P) ∂P at he
  dsimp only [K] at he
  simp only [← mul_div_assoc,integral_div] at he
  have hPost := (div_left_inj' hc.ne').mp he
  obtain ⟨A,hmA,hA⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P Y
    (fun t => (hYa t).mono (F.le t) le_rfl) (by
      filter_upwards [hData,M.levy.cadlag_ae] with ω ho hp t
      have E : (fun s => Y s ω)=(fun s => upper M b x s ω) := funext ho.1
      rw [E]
      exact continuousWithinAt_const.sub ((continuousWithinAt_const.max
        ((Noba2021.Bridges.runningSupForCadlag (X ω) hp (congrFun M.levy.start_zero ω)).2.2 t)).sub (hp t).1))
  have hR : Integrable R P := Mata2024.Bridges.occupationOuterIntegrable P α hα (upper M b x) A
    (fun ω => min (strictBelow (upper M b x) 0 ω) (τ ω)) (fun ω => min (T ω) (τ ω)) f C hC hf hB hmA
    ((hTm.min hτ).measurable.mono (hTm.min hτ).measurableSpace_le le_rfl)
    (by filter_upwards [hData,hA] with ω hD hA; exact ⟨fun t => (hD.1 _).symm.trans (hA t).symm,congrArg (fun u => min u (τ ω)) hD.2.1.symm⟩)
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hIG : Integrable (fun ω => G (x,X ω)) P :=
    (integrable_const (C/α)).mono' (hmG.comp (measurable_const.prodMk hmX)).aestronglyMeasurable
      (Eventually.of_forall (fun ω => hBG (x,X ω)))
  have hIW : Integrable (fun ω => W ω*G (U ω,V ω)) P :=
    (hIG.sub hR).congr (hsplit.mono (fun ω h => by change G (x,X ω)-R ω=_; linarith))
  change H x=(∫ ω,R ω ∂P)+_
  rw [eq x,integral_congr_ae hsplit,integral_add hR hIW,hPost]
  congr 1
  apply integral_congr_ae
  filter_upwards [hData] with ω hd
  rw [← eq (U ω)]
  by_cases ht : τ ω=⊤
  · simp [W,ht,disc]
  · obtain ⟨t,ht'⟩ := WithTop.ne_top_iff_exists.mp ht
    have H' := hd.2.2 t ht'.symm
    rw [show (τ ω).untopD 0=t by rw [← ht',WithTop.untopD_coe],← H']
    simp only [W,hd.2.1,H]
