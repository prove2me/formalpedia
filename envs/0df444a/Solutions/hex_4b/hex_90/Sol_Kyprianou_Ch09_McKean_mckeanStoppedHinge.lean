-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanStoppedHinge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:52:15.701426+00:00
-- url     : https://prove2.me/submissions/47d2c528-1727-45ee-825c-164584553bfe

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
import Theorems.hex_e7.hex_c7.Thm_Kyprianou_Ch09_McKean_mckeanPathHorizonGeometry
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_aa.hex_96.Thm_Kyprianou_Ch09_McKean_sourceActualRestart
import Theorems.hex_3f.hex_22.Thm_Kyprianou_Ch09_McKean_rawExtendedInfimum
import Theorems.hex_6d.hex_8a.Thm_Kyprianou_Ch09_McKean_aeIndependentProductMap
import Theorems.hex_fd.hex_4e.Thm_Kyprianou_Ch09_McKean_killedPutCandidateLIntegral
import Theorems.hex_0e.hex_94.Thm_Kyprianou_Ch09_McKean_gatedProductRemoveRestrict
import Theorems.hex_a1.hex_13.Thm_Kyprianou_Ch09_McKean_exponentialClockNoFiniteAtoms
import Theorems.hex_7e.hex_60.Thm_Kyprianou_Ch09_McKean_gatedLowerHingeGeometry
import Theorems.hex_f5.hex_c6.Thm_Kyprianou_Ch09_McKean_residualPathGeometry
import Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem privateStoppedPayoffRestricted {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (V : ℝ → ℝ) (q x : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hNonneg : ∀ y, 0 ≤ V y)
    (hInt : Integrable (stoppedGain X V q x (fun _ => 0) τ) P) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    ENNReal.ofReal (∫ ω, stoppedGain X V q x (fun _ => 0) τ ω ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * (T ω : ℝ))) *
        ENNReal.ofReal (V (x + X (T ω) ω)) ∂P' := by
  intro T P'
  have hPos : ∀ᵐ ω ∂P, 0 ≤ stoppedGain X V q x (fun _ => 0) τ ω :=
    Filter.Eventually.of_forall fun ω => by
      unfold stoppedGain
      induction τ ω using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe t => exact mul_nonneg (Real.exp_nonneg _) (hNonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hInt hPos]
  let S := {ω | τ ω ≠ ⊤}
  have hS : MeasurableSet S := ((measurableSet_singleton _).preimage hτ).compl
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro ω
  by_cases h : τ ω = ⊤
  · simp [stoppedGain, S, Set.indicator, h]
  · have hmem : ω ∈ S := h
    rw [Set.indicator_of_mem hmem]
    unfold stoppedGain
    dsimp only [T]
    lift τ ω to ℝ≥0 using h with t
    rw [WithTop.untopD_coe, ENNReal.ofReal_mul (Real.exp_nonneg _)]
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    ∀ x : ℝ,
      let m := killedInfimumMoment P ν X e
      let z := Real.log (K*m)
      let τ := firstStrictBelow (fun t ω => x + X t ω) z
      let V := mckeanPutFormula P ν X e K
      (∀ σ, AdmissibleStop F σ →
        (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) ≤ V x) ∧
      (∀ σ, AdmissibleStop F σ → (∀ᵐ ω ∂P, σ ω ≤ τ ω) →
        (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) = V x) := by
  intro x m z τ V
  let M := ν.map e
  let Y := fun ω t => X t ω
  obtain ⟨hMprob,hM⟩ := Kyprianou.Ch09.McKean.actualHorizonPushforward ν q e hClock hDomain.1
  haveI : IsProbabilityMeasure M := hMprob
  have hR := Kyprianou.Ch09.McKean.mckeanPathHorizonGeometry P ν F X e q hX hClock hDomain
  have hq : 0 ≤ q := hDomain.2.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)
  have hYm : Measurable Y := by
    apply measurable_pi_lambda
    intro t
    have hXt : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hXt.mono (F.le t) le_rfl
  obtain ⟨J,hJM,hJS⟩ := Kyprianou.Ch09.McKean.rawExtendedInfimum
  have hPR : (P.prod ν).map (fun p : Ω × E => (p.1, e p.2)) = P.prod M := by
    simpa only [M, id_eq, Measure.map_id] using Kyprianou.Ch09.McKean.aeIndependentProductMap
      P ν id e measurable_id.aemeasurable hClock
  have hJraw : (fun p : Ω × E => J (Y p.1,e p.2)) =ᵐ[P.prod ν]
      (fun p => pathInfAt X (e p.2) p.1) := by
    have hM' : ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M), J (Y p.1,p.2) = pathInfAt X p.2 p.1 := by
      filter_upwards [hR] with p hp
      exact hJS _ hp.1 hp.2.1 hp.2.2.1 _ hp.2.2.2.2
    rw [← hPR] at hM'
    exact ae_of_ae_map (measurable_fst.aemeasurable.prodMk hClock.comp_snd) hM'
  obtain ⟨hI,hI0⟩ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum
    P ν F X e q K hX hClock hK hDomain
  obtain ⟨hm,_,hV,hMajor,_,_⟩ := Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope
    (P.prod ν) (fun p : Ω × E => pathInfAt X (e p.2) p.1) hI hI0 K hK
  have hVB (y : ℝ) : 0 ≤ V y ∧ V y ≤ K :=
    ⟨(le_max_right _ _).trans (hMajor y).1,(hMajor y).2⟩
  have hz : Real.exp z = K*m := Real.exp_log (mul_pos hK hm)
  let gZ := fun y : ℝ => max (Real.exp z - Real.exp y) 0
  let β := fun y : ℝ => ENNReal.ofReal (gZ y / m)
  have hβ : Measurable β :=
    (((measurable_const.sub Real.measurable_exp).max measurable_const).div measurable_const).ennreal_ofReal
  have hVmap (y : ℝ) : ENNReal.ofReal (V y) =
      ∫⁻ p : Ω × WithTop ℝ≥0, β (y + J (Y p.1,p.2)) ∂(P.prod M) := by
    simpa only [V,mckeanPutFormula,M,β,gZ,hz] using Kyprianou.Ch09.McKean.killedPutCandidateLIntegral P ν Y
      hYm e hClock J hJM (fun p : Ω × E => pathInfAt X (e p.2) p.1)
      hI hJraw K m hK hm y
  have hAtom := Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms M q hM
  have hσmain (σ : Ω → WithTop ℝ≥0) (hσ : AdmissibleStop F σ) :
      (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) ≤ V x ∧
      ((∀ᵐ ω ∂P, σ ω ≤ τ ω) →
        (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) = V x) := by
    let T := fun ω => (σ ω).untopD (0 : ℝ≥0)
    let W := fun ω u => X (T ω+u) ω - X (T ω) ω
    let C := {p : Ω × WithTop ℝ≥0 | σ p.1 < p.2}
    let L := fun p : Ω × WithTop ℝ≥0 => β (x + X (T p.1) p.1 + J (W p.1,p.2-(T p.1 : WithTop ℝ≥0)))
    let L₀ := fun p : Ω × WithTop ℝ≥0 => β (x + J (Y p.1,p.2))
    obtain ⟨hσm,hU,hW,_⟩ := Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX σ hσ
    have hInt := Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable P X V q x K hq
      hV.measurable hVB σ hσm (measurable_snd.comp hU)
    have hRest :=
      privateStoppedPayoffRestricted P X V q x σ hσm
        (fun y => (hVB y).1) hInt
    let H := fun p : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 =>
      β (x + p.1.1.2 + J (p.1.2,p.2))
    have hHM : Measurable H := hβ.comp
      ((measurable_const.add (measurable_snd.comp (measurable_fst.comp measurable_fst))).add
        (hJM.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hRestart := Kyprianou.Ch09.McKean.sourceActualRestart P ν F X hX e q
      hClock hDomain.1 σ hσ H hHM
    have hTest : (∫⁻ p, C.indicator L p ∂(P.prod M)) =
        ENNReal.ofReal (∫ ω, stoppedGain X V q x (fun _ => 0) σ ω ∂P) := by
      rw [← Kyprianou.Ch09.McKean.gatedProductRemoveRestrict P M σ hσm L]
      change (∫⁻ p, _ ∂_) = _
      refine hRestart.trans ?_
      rw [hRest]
      apply lintegral_congr
      intro ω
      congr 1
      exact (hVmap (x + X (T ω) ω)).symm
    have hPoint : ∀ᵐ p ∂(P.prod M), C.indicator L p ≤ L₀ p ∧
        (σ p.1 ≤ τ p.1 → (σ p.1 = ⊤ ∨ σ p.1 ≠ p.2) → C.indicator L p = L₀ p) := by
      filter_upwards [hR] with p hp
      let f := fun u => x + Y p.1 u
      let S := {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ p.2}
      have h0 : (0 : ℝ≥0) ∈ S := (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ p.2 from bot_le)
      have hYS : (Y p.1 '' S).Nonempty := ⟨Y p.1 0,0,h0,rfl⟩
      have hF : BddBelow (f '' S) := by
        obtain ⟨a, ha⟩ := hp.2.2.2.2
        refine ⟨x+a,?_⟩
        rintro _ ⟨s,hs,rfl⟩
        change x+a ≤ x+Y p.1 s
        linarith [ha ⟨s,hs,rfl⟩]
      have hf (s : ℝ≥0) : ContinuousWithinAt f (Ici s) s := continuousWithinAt_const.add (hp.2.1 s)
      have hInf : x + J (Y p.1,p.2) = sInf (f '' S) := by
        rw [hJS _ hp.1 hp.2.1 hp.2.2.1 _ hp.2.2.2.2,
          show f '' S = (OrderIso.addLeft x) '' (Y p.1 '' S) by rw [← image_image]; rfl]
        exact (OrderIso.addLeft x).map_csInf' hYS hp.2.2.2.2
      obtain ⟨hLe,hEq⟩ := Kyprianou.Ch09.McKean.gatedLowerHingeGeometry f z
        (σ p.1) p.2 hp.2.2.2.1 hf hF
      have hGate : C.indicator L p = ENNReal.ofReal
          ((if σ p.1 < p.2 then
              gZ (f (T p.1) + sInf (W p.1 '' {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ p.2-(T p.1 : WithTop ℝ≥0)}))
            else 0) / m) := by
        by_cases hs : σ p.1 < p.2
        · have hST : (T p.1 : WithTop ℝ≥0) ≤ p.2 := by
            have hne : σ p.1 ≠ ⊤ := ne_of_lt (hs.trans_le le_top)
            dsimp only [T]
            lift σ p.1 to ℝ≥0 using hne with u
            simpa only [WithTop.untopD_coe] using hs.le
          obtain ⟨hW0,hWR,hWF,hWB⟩ := Kyprianou.Ch09.McKean.residualPathGeometry
            (Y p.1) (T p.1) p.2 hST hp.2.1 hp.2.2.1 hp.2.2.2.2
          have hWJ := hJS (W p.1) hW0 hWR hWF _ hWB
          simp only [C, Set.indicator_of_mem (show p ∈ C from hs), if_pos hs, L, β, f, Y, hWJ]
        · simp [Set.indicator, C, hs]
      rw [hGate, show L₀ p = ENNReal.ofReal (gZ (sInf (f '' S)) / m) by simp only [L₀, β, hInf]]
      have hShift : (fun u => f (T p.1+u) - f (T p.1)) = W p.1 := by
        funext u
        dsimp only [f,Y,W]
        ring
      simp only [T, hShift] at hLe hEq ⊢
      refine ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hLe hm.le),?_⟩
      intro hτ hNe
      rw [hEq hτ hNe]
    have hVx : ENNReal.ofReal (V x) = ∫⁻ p, L₀ p ∂(P.prod M) := hVmap x
    have hUp : ∫⁻ p, C.indicator L p ∂(P.prod M) ≤ ∫⁻ p, L₀ p ∂(P.prod M) :=
      lintegral_mono_ae (hPoint.mono fun _ h => h.1)
    rw [hTest, ← hVx] at hUp
    refine ⟨(ENNReal.ofReal_le_ofReal_iff (hVB x).1).mp hUp,?_⟩
    intro hτ
    have hTie : ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M), σ p.1 = ⊤ ∨ σ p.1 ≠ p.2 := by
      rw [ae_iff]
      let D := {p : Ω × WithTop ℝ≥0 | σ p.1 ≠ ⊤ ∧ σ p.1 = p.2}
      rw [show {p : Ω × WithTop ℝ≥0 | ¬(σ p.1 = ⊤ ∨ σ p.1 ≠ p.2)} = D by ext p; simp [D]]
      have hD : MeasurableSet D :=
        ((measurableSet_singleton _).preimage (hσm.comp measurable_fst)).compl.inter
          (measurableSet_eq_fun (hσm.comp measurable_fst) measurable_snd)
      rw [Measure.prod_apply hD]
      have hd (ω : Ω) : M (Prod.mk ω ⁻¹' D) = 0 := by
        by_cases hw : σ ω = ⊤
        · rw [show Prod.mk ω ⁻¹' D = ∅ by ext r; simp [D,hw], measure_empty]
        · rw [show Prod.mk ω ⁻¹' D = {σ ω} by ext r; simp [D,hw,eq_comm]]
          lift σ ω to ℝ≥0 using hw with t
          exact hAtom t
      simp [hd]
    have hExact : ∫⁻ p, C.indicator L p ∂(P.prod M) = ∫⁻ p, L₀ p ∂(P.prod M) := by
      apply lintegral_congr_ae
      filter_upwards [hPoint,Measure.quasiMeasurePreserving_fst.ae hτ,hTie] with p hp hτp htp
      exact hp.2 hτp htp
    rw [hTest, ← hVx] at hExact
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (hVB x).1).mp hExact.le)
      ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg (by
        intro ω
        unfold stoppedGain
        induction σ ω using WithTop.recTopCoe with
        | top => exact le_rfl
        | coe t => exact mul_nonneg (Real.exp_nonneg _) (hVB _).1))).mp hExact.ge)
  exact ⟨fun σ hσ => (hσmain σ hσ).1, fun σ hσ => (hσmain σ hσ).2⟩
