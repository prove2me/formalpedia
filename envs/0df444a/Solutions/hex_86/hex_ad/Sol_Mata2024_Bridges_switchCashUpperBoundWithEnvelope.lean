-- Prove2me | solution 1 for Mata2024.Bridges.switchCashUpperBoundWithEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:12.018866+00:00
-- url     : https://prove2.me/submissions/aaaec4c0-e58a-412f-9dcc-bf4f11d1d918

import Theorems.hex_57.hex_2c.Thm_Mata2024_Bridges_discountedRegulatorsFromSegmentBounds
import Theorems.hex_b6.hex_e7.Thm_Mata2024_Bridges_regulatorPathDiscountClip
import Theorems.hex_7e.hex_fc.Thm_Mata2024_Bridges_switchEnvelopeIntegrability
import Theorems.hex_ec.hex_bf.Thm_Mata2024_Bridges_switchPathSegmentEnvelope
import Theorems.hex_72.hex_22.Thm_Mata2024_Bridges_finiteUnitEnvelope
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (i : E) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x ≥ 0, ∀ π : Policy Ω,
      switchAdmissible S i x π → switchNPV S i π.L ≤ ENNReal.ofReal x+B+switchNPV S i π.R := by
  obtain ⟨a,c,ha,hkBound,hDisc⟩ := Mata2024.Bridges.switchDiscountBound S hS.1
  let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
    ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
      (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
  let P := S.Pmap i
  let W (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let B (n : ℕ) (ω : Ω) := G (S.hold n ω,S.driver (n,S.state n ω) ω) +
    ENNReal.ofReal (|S.mark (n,S.state n ω,S.state (n+1) ω) ω|)
  let Z (ω : Ω) := ∑' n,W n ω*B n ω
  have H := Mata2024.Bridges.switchEnvelopeIntegrability S hS i a ha
  have hB : ∀ n, Measurable (B n) := H.1
  have hZ : (∫⁻ ω,Z ω ∂P) < ⊤ := H.2
  have hmW (n : ℕ) : Measurable (W n) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      ((measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun l _ =>
        (hS.1.2.2.2.1 l).2)).const_mul _))
  have hmZ : Measurable Z := Measurable.tsum (fun n => (hmW n).mul (hB n))
  refine ⟨∫⁻ ω,Z ω ∂P,hZ,fun x hx π hp => ?_⟩
  let uL (ω : Ω) := ∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
    ∂pathMeasure (fun u => π.L u ω)
  let uR (ω : Ω) := ∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
    ∂pathMeasure (fun u => π.R u ω)
  have hRaw := hS.1
  obtain ⟨_,_,_,_,_,_,_,_,hCad,_,_,_,_⟩ := hRaw
  have hLe : ∀ᵐ ω ∂P, uL ω ≤ ENNReal.ofReal x+Z ω+uR ω := by
    filter_upwards [hDisc i,hp.1.2.2,hp.2.1,ae_lt_top hmZ hZ.ne,hCad i,
      Mata2024.Bridges.switchEpochBracket S hS.1 i,
      Mata2024.Bridges.switchPathSegmentEnvelope S hS.1 i] with ω hd hP hU hfin hDRV hE hSeg
    have hWpos (n : ℕ) : 0 < W n ω := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hfinB (n : ℕ) : B n ω ≠ ⊤ := by
      intro htop
      have hN : W n ω * B n ω ≤ Z ω := ENNReal.le_tsum n
      rw [htop,ENNReal.mul_top (hWpos n).ne'] at hN
      exact hfin.not_ge hN
    let B₀ (n : ℕ) := (B n ω).toReal
    have hB₀ (n : ℕ) : ENNReal.ofReal (B₀ n) = B n ω := ENNReal.ofReal_toReal (hfinB n)
    have hDriver (n : ℕ) (t : ℝ≥0) (ht : t ≤ S.hold n ω) :
        ENNReal.ofReal (|S.driver (n,S.state n ω) ω t|) ≤ G (S.hold n ω,S.driver (n,S.state n ω) ω) :=
      Mata2024.Bridges.finiteUnitEnvelope _ (hDRV n (S.state n ω)).1
        (fun s => ((hDRV n (S.state n ω)).2 s).1) _ _ ht
    have hMagnitude (t : ℝ≥0) : |S.X t ω| ≤ ∑ n ∈ Finset.range (segmentIndex S t ω+1), B₀ n := by
      apply hSeg B₀ (fun _ => ENNReal.toReal_nonneg) _ _ t t le_rfl
      · intro n u hu
        have h : ENNReal.ofReal (|S.driver (n,S.state n ω) ω u|) ≤ B n ω :=
          (hDriver n u hu).trans le_self_add
        simpa [B₀,abs_nonneg] using ENNReal.toReal_mono (hfinB n) h
      · intro n
        have h : ENNReal.ofReal (|S.driver (n,S.state n ω) ω (S.hold n ω)|+
                |S.mark (n,S.state n ω,S.state (n+1) ω) ω|) ≤ B n ω := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact add_le_add (hDriver n _ le_rfl) le_rfl
        simpa [B₀,ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))] using
          ENNReal.toReal_mono (hfinB n) h
    let k (t : ℝ) := S.q (S.H t.toNNReal ω)
    let L (t : ℝ≥0) := π.L t ω
    let R (t : ℝ≥0) := π.R t ω
    let τ (n : ℕ) := epoch S n ω
    let v (n : ℕ) := B n ω
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    have hk : Measurable k := hd.1
    have hk' : ∀ t, a ≤ k t ∧ k t ≤ c := fun t => hkBound (S.H t.toNNReal ω)
    have hloc : LocallyIntegrable k volume := by
      apply locallyIntegrable_iff.mpr
      intro K hK
      haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
      exact Integrable.of_bound hk.aestronglyMeasurable c (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hk' t).1)]
        exact (hk' t).2)
    have hLR (t : ℝ≥0) : ENNReal.ofReal (L t) ≤ ENNReal.ofReal x +
        (∑' n, if τ n ≤ t then v n else 0)+ENNReal.ofReal (R t) := by
      have hRnon : 0 ≤ R t := hP.2.2.2.1.trans (hP.2.1 bot_le)
      have hN : 0 ≤ ∑ n ∈ Finset.range (segmentIndex S t ω+1),B₀ n :=
        Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      have hL : L t ≤ x+(∑ n ∈ Finset.range (segmentIndex S t ω+1),B₀ n)+R t := by
        have U := hU t
        change 0 ≤ x+S.X t ω-L t+R t at U
        linarith [(le_abs_self (S.X t ω)).trans (hMagnitude t)]
      apply (ENNReal.ofReal_le_ofReal hL).trans
      rw [ENNReal.ofReal_add (add_nonneg hx hN) hRnon,ENNReal.ofReal_add hx hN,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      refine add_le_add (add_le_add le_rfl ?_) le_rfl
      change (∑ n ∈ Finset.range (segmentIndex S t ω+1), ENNReal.ofReal (B₀ n)) ≤ _
      simp only [hB₀]
      let F (n : ℕ) := if τ n ≤ t then v n else 0
      have hIn (n : ℕ) (hn : n ∈ Finset.range (segmentIndex S t ω+1)) :
          B n ω = F n := by
        have hp₀ := (hE.2.2.2.2 t (segmentIndex S t ω)).mp rfl
        have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        have hτ : τ n ≤ t := (hE.1.monotone hn').trans hp₀.1
        simp [F,hτ,v]
      rw [Finset.sum_congr rfl hIn]
      exact ENNReal.sum_le_tsum _
    have hInj := Mata2024.Bridges.discountedRegulatorsFromSegmentBounds k hk hloc a c x ha hk'
      L R hP.1 hP.2.2.1 hP.2.2.2.2.1 hP.2.1 hP.2.2.2.1 hP.2.2.2.2.2 τ v hLR
    have hClL := Mata2024.Bridges.regulatorPathDiscountClip L hP.1 hP.2.2.1 hP.2.2.2.2.1
      (ENNReal.ofReal ∘ D)
    have hClR := Mata2024.Bridges.regulatorPathDiscountClip R hP.2.1 hP.2.2.2.1 hP.2.2.2.2.2
      (ENNReal.ofReal ∘ D)
    change uL ω = (∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure L) at hClL
    change uR ω = (∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure R) at hClR
    rw [hClL,hClR]
    apply hInj.trans
    have hWZ : (∑' n, ENNReal.ofReal (discount S (τ n) ω)*v n) ≤ Z ω :=
      ENNReal.tsum_le_tsum (fun n => mul_le_mul' (ENNReal.ofReal_le_ofReal ((hd.2 (τ n)).2)) le_rfl)
    exact add_le_add (add_le_add le_rfl hWZ) le_rfl
  change (∫⁻ ω,uL ω ∂P) ≤ ENNReal.ofReal x+(∫⁻ ω,Z ω ∂P)+(∫⁻ ω,uR ω ∂P)
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal x+Z ω)+uR ω ∂P := lintegral_mono_ae hLe
    _ = _ := by
      letI : IsProbabilityMeasure P := (hS.1.2.2.1 i).2.1
      have hmK : Measurable (fun ω => ENNReal.ofReal x+Z ω) := measurable_const.add hmZ
      rw [lintegral_add_left hmK,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
