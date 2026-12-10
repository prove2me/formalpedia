-- Prove2me | solution 1 for Mata2024.barrier_terminal_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:57:33.488975+00:00
-- url     : https://prove2.me/submissions/b129b3e0-261c-42a4-9640-3fefff21dfcf

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_aa.Thm_Noba2021_Bridges_modelAlternatingCountMoments
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_66.hex_6b.Thm_Mata2024_Bridges_barrierRegulatorJointVersions
import Theorems.hex_49.hex_d4.Thm_Mata2024_Bridges_modelBarrierWidthReserveL1
import Theorems.hex_8a.hex_1b.Thm_Mata2024_Bridges_expectedUpperEpisodeRewardSum
import Theorems.hex_6b.hex_fc.Thm_Mata2024_Bridges_exponentialUpperEpisodeIndicator
import Theorems.hex_b9.hex_e7.Thm_Mata2024_Bridges_barrierExponentialOccupationVersion
import Theorems.hex_ce.hex_63.Thm_Mata2024_Bridges_terminalWidthProductDerivative
import Theorems.hex_85.hex_3a.Thm_Mata2024_Bridges_hresAsDrawdownOccupation
import Theorems.hex_46.hex_34.Thm_Mata2024_Bridges_upperPayoffNonnegativeCongr
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b x : ℝ) (hb : 0 < b) :
  let α := q+r;
    let A := fun a => fullOccupation M α x (barrier M a x) w;
    let den := 1 - nu M α b * nuX M α 0 b;
    Tendsto (fun ε : ℝ => (A (b+ε)-A b)/ε) (𝓝[>] 0)
      (𝓝 (nuX M α x b * Hres M α b (rightSlope w) b / den)) := by
  classical
  dsimp only
  let α := q+r
  have hα : 0<α := add_pos hq hr
  let μ := P.prod (expMeasure α)
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let T := {a : ℝ // 0<a}
  choose U D hUD using fun a : T => Noba2021.Bridges.modelAlternatingCountMoments N α a.1 x hα a.2
  let Uall (a : ℝ) : ℕ→Ω→WithTop ℝ≥0 := if h : 0<a then U ⟨a,h⟩ else fun _ _ => ⊤
  let Dall (a : ℝ) : ℕ→Ω→WithTop ℝ≥0 := if h : 0<a then D ⟨a,h⟩ else fun _ _ => ⊤
  have hClocks (a : ℝ) (ha : 0<a) := hUD (⟨a,ha⟩ : T)
  simp only [← show ∀ a : T, Uall a.1=U a from fun a => dif_pos a.2,
    ← show ∀ a : T, Dall a.1=D a from fun a => dif_pos a.2] at hClocks
  obtain ⟨Y,hmY,hY,hCash⟩ := Mata2024.Bridges.barrierRegulatorJointVersions N x
  choose L' R' hLR' using fun a : T => hCash a.1 a.2
  let L (a : ℝ) : Ω×ℝ→ℝ := if h : 0<a then L' ⟨a,h⟩ else fun _ => 0
  let R (a : ℝ) : Ω×ℝ→ℝ := if h : 0<a then R' ⟨a,h⟩ else fun _ => 0
  have hmL (a : ℝ) : Measurable (L a) := by
    by_cases h : 0<a
    · simpa only [L,dif_pos h] using (hLR' ⟨a,h⟩).1
    · simp [L,h]
  have hmR (a : ℝ) : Measurable (R a) := by
    by_cases h : 0<a
    · simpa only [R,dif_pos h] using (hLR' ⟨a,h⟩).2.1
    · simp [R,h]
  have hLR (a : ℝ) (ha : 0<a) : ∀ᵐ ω ∂P, ∀ t,
      L a (ω,t)=(Noba2021.barrier N a x).L t.toNNReal ω ∧
      R a (ω,t)=(Noba2021.barrier N a x).R t.toNNReal ω := by
    simpa only [L,R,dif_pos ha] using (hLR' ⟨a,ha⟩).2.2
  let Z (a : ℝ) (z : Ω×ℝ) := max 0 (Y z-L a z+R a z)
  have hmZ (a : ℝ) : Measurable (Z a) := measurable_const.max ((hmY.sub (hmL a)).add (hmR a))
  have hZ (a : ℝ) (ha : 0<a) : ∀ᵐ ω ∂P, ∀ t,
      Z a (ω,t)=Noba2021.reserve N x (Noba2021.barrier N a x) t.toNNReal ω := by
    have H := (Noba2021.reflection_exists P F N a x (Or.inl ha)).1.2
    filter_upwards [hLR a ha,hY,H] with ω ho hy hz
    intro t
    dsimp only [Z]
    rw [hy t,(ho t).1,(ho t).2]
    exact max_eq_right (hz.1 t.toNNReal).1
  let S (n : ℕ) : Set (Ω×ℝ) := {z | Uall b n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
    (z.2.toNNReal:WithTop ℝ≥0)<Dall b n z.1}
  let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
  have HB := hClocks b hb
  have hm (T : Ω→WithTop ℝ≥0) (hT : IsStoppingTime F T) :
      Measurable (fun ω => (T ω:ℝ≥0∞)) := hT.measurable.mono hT.measurableSpace_le le_rfl
  have hInd := Mata2024.Bridges.exponentialUpperEpisodeIndicator P α hα (Uall b) (Dall b)
    (fun n => hm _ (HB.1 n).1) (fun n => hm _ (HB.1 n).2) HB.2.2.2.2.2.2.2
  let O (a : ℝ) := fullOccupation M α x (barrier M a x) w
  let fw (y : ℝ) := w (max 0 y)
  let f (y : ℝ) := rightSlope w (max 0 y)
  let C := β*α/r
  have hC : 0≤C := div_nonneg (mul_nonneg (by linarith) hα.le) hr.le
  obtain ⟨hs,hfB,hc,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hw.2.2.1 hw.2.2.2.1
  have hfC (y : ℝ) : 0≤f y ∧ f y≤C := hfB _ (le_max_left 0 y)
  have hmf : Measurable f := Antitone.measurable (by
    intro u v huv
    have H := max_le_max_left 0 huv
    rcases H.eq_or_lt with he|hl
    · exact (congrArg (rightSlope w) he).ge
    · exact (hc _ (le_max_left 0 u) _ hl).1.trans (hc _ (le_max_left 0 u) _ hl).2)
  have hmw : Measurable fw :=
    (hw.1.comp_continuous (continuous_const.max continuous_id) (fun y => le_max_left 0 y)).measurable
  have hwL (u : ℝ) (hu : 0≤u) (v : ℝ) (hv : 0≤v) : |fw u-fw v| ≤ C*|u-v| := by
    dsimp only [fw]
    rw [max_eq_right hu,max_eq_right hv]
    rcases le_total u v with h|h
    · have h' := hw.2.2.2.1 u hu v h
      rw [abs_of_nonpos (sub_nonpos_of_le (sub_nonneg.mp h'.1)),
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [h'.2]
    · have h' := hw.2.2.2.1 v hv u h
      rw [abs_of_nonneg h'.1,abs_of_nonneg (sub_nonneg.mpr h)]
      exact h'.2
  have hs' (u : ℝ) (hu : 0≤u) :
      Tendsto (fun ε : ℝ => (fw (u+ε)-fw u)/ε) (𝓝[>]0) (𝓝 (f u)) := by
    change Tendsto _ _ (𝓝 (rightSlope w (max 0 u)))
    rw [max_eq_right hu]
    refine (hs u hu).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε he
    have he' : 0<ε := he
    simp only [fw,max_eq_right hu,max_eq_right (add_nonneg hu he'.le)]
  have heZ (ε : ℝ) (he : 0<ε) : ∀ᵐ z ∂μ, ∀ a : ℝ, a=b ∨ a=b+ε →
      Z a z=Y z-L a z+R a z := by
    have H (a : ℝ) (ha : 0<a) : ∀ᵐ ω ∂P, ∀ t,Z a (ω,t)=Y (ω,t)-L a (ω,t)+R a (ω,t) := by
      filter_upwards [hZ a ha,hY,hLR a ha] with ω hz hy hl
      intro t
      rw [hz t,hy t,(hl t).1,(hl t).2]
      rfl
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (H b hb),
      Measure.quasiMeasurePreserving_fst.ae (H (b+ε) (add_pos hb he))] with z h1 h2
    obtain ⟨ω,t⟩ := z
    rintro a (rfl|rfl)
    · exact h1 t
    · exact h2 t
  have hD (ε : ℝ) (he : 0<ε) : ∀ᵐ z ∂μ,(Z (b+ε) z-Z b z)/ε∈Icc (0:ℝ) 1 := by
    have H := Noba2021.barrier_perturbation P F N b (b+ε) x (Or.inl hb) (lt_add_of_pos_right _ he)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae H,
      Measure.quasiMeasurePreserving_fst.ae (hZ b hb),
      Measure.quasiMeasurePreserving_fst.ae (hZ _ (add_pos hb he))] with z h h0 h1
    obtain ⟨ω,t⟩ := z
    have hp := h.2.2 t.toNNReal
    rw [h0 t,h1 t]
    refine ⟨div_nonneg hp.1 he.le,(div_le_iff₀ he).mpr ?_⟩
    simpa only [one_mul,add_sub_cancel_left] using hp.2
  have hL1 := Mata2024.Bridges.modelBarrierWidthReserveL1 N α x b hα hb Uall Dall hClocks L R hmL hmR hLR
  have hL1' : Tendsto (fun ε : ℝ => ∫ z, |(Z (b+ε) z-Z b z)/ε-m z| ∂μ) (𝓝[>]0) (𝓝 0) := by
    apply hL1.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε he
    apply integral_congr_ae
    filter_upwards [heZ ε he] with z hz
    rw [hz _ (Or.inl rfl),hz _ (Or.inr rfl)]
    congr 2
    ring
  have hO (a : ℝ) (ha : b≤a) := Mata2024.Bridges.barrierExponentialOccupationVersion M α a x hα
    (hb.trans_le ha) w hw.1 (Z a) (hmZ a) (hZ a (hb.trans_le ha))
  have hew (a : ℝ) : (fun z => fw (Z a z)) = (fun z => w (Z a z)) := by
    funext z
    exact congrArg w (max_eq_right (show 0≤Z a z from le_max_left _ _))
  have hR := Mata2024.Bridges.expectedUpperEpisodeRewardSum N α b x hα hb f hmf C hfC
    (Uall b) (Dall b) HB.1 HB.2.1 HB.2.2.1 HB.2.2.2.1 HB.2.2.2.2.2.2.2
    (Z b) (hmZ b) (hZ b hb)
  have hres := (Mata2024.Bridges.hresAsDrawdownOccupation M α b hb.le f).symm.trans
    (Mata2024.Bridges.upperPayoffNonnegativeCongr M α b b f (rightSlope w)
      (fun z hz => by simp only [f,max_eq_right (show 0≤z from hz)]))
  let target := nuX M α x b * Hres M α b (rightSlope w) b / (1-nu M α b*nuX M α 0 b)
  have hRF : (∫ z,m z*f (Z b z) ∂μ)=α*target := by
    have he (z : Ω×ℝ) : m z*f (Z b z) = (⋃ n,S n).indicator (f ∘ Z b) z := by
      by_cases h : z∈⋃ n,S n <;> simp [m,h]
    simp_rw [he]
    rw [hR,HB.2.2.2.2.2.1]
    let J := ∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:WithTop ℝ≥0)<Noba2021.firstAbove
        (fun u (_ : Unit) => LevyExtrema.SBA.runSup (fun v => N.X v ω) u - N.X u ω) b ()
      then Real.exp (-α*t)*f (b-(LevyExtrema.SBA.runSup (fun v => N.X v ω) t.toNNReal-N.X t.toNNReal ω))
      else 0 ∂volume ∂P
    change α*(Noba2021.nuX N α x b/(1-Noba2021.nu N α b*Noba2021.nuX N α 0 b))*J = _
    have hJ : J=Hres M α b (rightSlope w) b := hres
    rw [hJ]
    change α*(nuX M α x b/(1-nu M α b*nuX M α 0 b))*_ = _
    unfold target
    ring
  exact Mata2024.Bridges.terminalWidthProductDerivative μ fw hmw C hC hwL f hs'
    Z b hmZ (fun a z => le_max_left _ _) m hInd.2.1 hInd.2.2.1 hD hL1' O α target hα
    (fun a ha => by rw [hew]; exact (hO a ha).1)
    (fun a ha => by rw [hew]; exact (hO a ha).2) hRF
