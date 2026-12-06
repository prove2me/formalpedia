-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.exponentialMomentFromWindows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:20:52.861423+00:00
-- url     : https://prove2.me/submissions/4f9a0079-ba93-42a3-a2df-da9990dff60d

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

/-- The probabilistic reduction from the unit-window moment and geometric
clock count to the actual Chapter 9 observed maximum. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t : ℝ≥0, Measurable (X t))
    (hZero : X 0 = fun _ => 0)
    (hCad : ∀ᵐ w ∂P, ProbabilityTheory.IsCadlag (fun t => X t w))
    (e : E → WithTop ℝ≥0)
    (hy : AEMeasurable (Kyprianou.Ch09.B1.expMaximum X e) (P.prod ν)) (heTop : ∀ᵐ u ∂ν, e u ≠ ⊤)
    (K : E → ℕ) (hK : AEMeasurable K ν)
    (hcover : ∀ᵐ u ∂ν, e u ≤ (((K u + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0))
    (n : ℕ) (hn : 1 ≤ n)
    (hCount : (∫⁻ m, ENNReal.ofReal (((m : ℝ)+1)^n) ∂(ν.map K)) < ⊤)
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ) (hG : Measurable G)
    (hGgeom : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (hUnit : Integrable (fun w => (Kyprianou.Ch09.B1.pathSupAt X (1 : WithTop ℝ≥0) w)^n) P)
    (hShift : ∀ k : ℕ, P.map (fun w s => X ((k : ℝ≥0)+s) w - X k w) =
      P.map (fun w s => X s w))
    (windowBound : ∀ (f : ℝ≥0 → ℝ) (B : ℕ → ℝ), (∀ k, 0 ≤ B k) →
      (∀ k : ℕ, ∀ s : ℝ≥0, s ≤ 1 → f ((k : ℝ≥0)+s) - f k ≤ B k) →
      ∀ N : ℕ, sSup (f '' Iic (N : ℝ≥0)) ≤ f 0 + ∑ k ∈ Finset.range N, B k)
    (windowMoment : ∀ (μ : Measure ℕ) [SFinite μ]
      (Z : Ω × ℕ → ℝ), Measurable Z → (∀ p, 0 ≤ Z p) →
      ∀ (H : ℕ → Ω → ℝ) (C : ℝ), 0 ≤ C →
        (∀ k, ∀ᵐ w ∂P, 0 ≤ H k w) →
        (∀ k, Integrable (fun w => H k w ^ n) P) →
        (∀ k, (∫ w, H k w ^ n ∂P) ≤ C) →
        (∀ m : ℕ, ∀ᵐ w ∂P, Z (w,m) ≤ ∑ k ∈ Finset.range (m+1), H k w) →
        ((∫⁻ m, ENNReal.ofReal (((m : ℝ)+1)^n) ∂μ) < ⊤) →
        Integrable (fun p => Z p ^ n) (P.prod μ)) :
    Integrable (fun p => Kyprianou.Ch09.B1.expMaximum X e p ^ n) (P.prod ν) := by
  let Y := Kyprianou.Ch09.B1.expMaximum X e
  change Integrable (fun p => Y p ^ n) (P.prod ν)
  let U : Ω → ℝ≥0 → ℝ := fun w t => X t w
  let D (k : ℕ) : Ω → ℝ≥0 → ℝ := fun w s => X ((k:ℝ≥0)+s) w - X k w
  let g : (ℝ≥0 → ℝ) → ℝ := fun f => max (G (f, (1 : WithTop ℝ≥0))) 0
  let H : ℕ → Ω → ℝ := fun k w => g (D k w)
  let Z : Ω × ℕ → ℝ := fun p => max (G (U p.1, (((p.2+1:ℕ):ℝ≥0):WithTop ℝ≥0))) 0
  have hUm : Measurable U := measurable_pi_lambda _ hXm
  have hDm (k : ℕ) : Measurable (D k) :=
    measurable_pi_lambda _ (fun s => (hXm ((k : ℝ≥0)+s)).sub (hXm k))
  have hg : Measurable g := (hG.comp measurable_prodMk_right).max measurable_const
  have hN : Measurable (fun m : ℕ => (((m+1:ℕ):ℝ≥0):WithTop ℝ≥0)) :=
    measurable_of_countable _
  have hZm : Measurable Z := (hG.comp ((hUm.comp measurable_fst).prodMk
    (hN.comp measurable_snd))).max measurable_const
  have hG0 (w : Ω) : U w 0 = 0 := congrFun hZero w
  have hBdd (w : Ω) (hw : ProbabilityTheory.IsCadlag (U w)) (t : ℝ≥0) :
      BddAbove (U w '' Iic t) := by
    have hb := Kyprianou.Ch01.cadlag_runningSup_bddAbove (U w) hw t
    convert hb using 1
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r,hr,rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨r,hr,rfl⟩
  have hAEBase : (fun w => (Kyprianou.Ch09.B1.pathSupAt X (1 : WithTop ℝ≥0) w)^n)
      =ᵐ[P] (fun w => g (U w)^n) := by
    filter_upwards [hCad] with w hw
    have hfinit : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ 1} = Iic (1 : ℝ≥0) := by
      ext s
      exact WithTop.coe_le_coe
    have hnon : 0 ≤ sSup (U w '' Iic (1 : ℝ≥0)) :=
      le_csSup (hBdd w hw 1) ⟨0, (show (0 : ℝ≥0) ≤ 1 from zero_le), hG0 w⟩
    unfold Kyprianou.Ch09.B1.pathSupAt
    change (sSup (U w '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ 1}))^n = _
    rw [hfinit]
    change _ = (max (G (U w, ((1 : ℝ≥0) : WithTop ℝ≥0))) 0)^n
    rw [hGgeom (U w) (hG0 w) (fun t => (hw t).1) (hBdd w hw) 1, max_eq_left hnon]
  have hBase : Integrable (fun w => g (U w)^n) P := hUnit.congr hAEBase
  let gpow := fun f : ℝ≥0 → ℝ => g f ^ n
  have hPowMeas : Measurable gpow := hg.pow_const n
  have hIP : Integrable gpow (P.map U) :=
    (integrable_map_measure hPowMeas.aestronglyMeasurable hUm.aemeasurable).mpr hBase
  have hHI (k : ℕ) : Integrable (fun w => H k w ^ n) P :=
    (integrable_map_measure hPowMeas.aestronglyMeasurable (hDm k).aemeasurable).mp
      (by rw [show P.map (D k) = P.map U from hShift k]; exact hIP)
  let C := ∫ w, g (U w)^n ∂P
  have hC : 0 ≤ C := integral_nonneg (fun w => pow_nonneg (le_max_right _ _) _)
  have hMean (k : ℕ) : (∫ w, H k w ^ n ∂P) ≤ C := by
    apply le_of_eq
    calc
      _ = ∫ f, gpow f ∂(P.map (D k)) :=
        (integral_map (hDm k).aemeasurable hPowMeas.aestronglyMeasurable).symm
      _ = ∫ f, gpow f ∂(P.map U) := by rw [show P.map (D k) = _ from hShift k]
      _ = _ := integral_map hUm.aemeasurable hPowMeas.aestronglyMeasurable
  have hB (m : ℕ) : ∀ᵐ w ∂P, Z (w,m) ≤ ∑ k ∈ Finset.range (m+1), H k w := by
    filter_upwards [hCad] with w hw
    have hAtN : G (U w, (((m+1:ℕ):ℝ≥0):WithTop ℝ≥0)) =
        sSup (U w '' Iic ((m+1:ℕ):ℝ≥0)) :=
      hGgeom _ (hG0 w) (fun t => (hw t).1) (hBdd w hw) _
    have hInc (k : ℕ) (u : ℝ≥0) (hu : u ≤ 1) : X ((k:ℝ≥0)+u) w - X k w ≤ H k w := by
      have hD0 : D k w 0 = 0 := by simp [D]
      have hDRC (s : ℝ≥0) : ContinuousWithinAt (D k w) (Ici s) s := by
        exact (((hw ((k:ℝ≥0)+s)).1.comp
          ((continuous_const.add continuous_id).continuousWithinAt)
          (fun _ ht => add_le_add_right ht (k : ℝ≥0))).sub continuousWithinAt_const)
      have hDB (T : ℝ≥0) : BddAbove (D k w '' Iic T) := by
        obtain ⟨m', hm'⟩ := hBdd w hw ((k:ℝ≥0)+T)
        refine ⟨m' - X k w, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        exact sub_le_sub_right (hm' ⟨(k:ℝ≥0)+s, add_le_add_right hs (k:ℝ≥0), rfl⟩) _
      have hG' := hGgeom (D k w) hD0 hDRC hDB 1
      change D k w u ≤ max (G (D k w, ((1 : ℝ≥0) : WithTop ℝ≥0))) 0
      rw [hG']
      exact (le_csSup (hDB 1) ⟨u,hu,rfl⟩).trans (le_max_left _ _)
    have hsum : 0 ≤ ∑ k ∈ Finset.range (m+1), H k w :=
      Finset.sum_nonneg (fun k _ => le_max_right _ _)
    change max (G (U w, (((m+1:ℕ):ℝ≥0):WithTop ℝ≥0))) 0 ≤ _
    rw [hAtN]
    apply max_le
    · simpa [hG0 w] using windowBound (U w) (fun k => H k w)
        (fun k => le_max_right _ _) hInc (m+1)
    · exact hsum
  let M := ν.map K
  letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hK
  have hZi := windowMoment M Z hZm (fun p => le_max_right _ _) H C hC
    (fun k => Eventually.of_forall fun w => le_max_right _ _) hHI hMean hB hCount
  let W : Ω × E → Ω × ℕ := fun p => (p.1, K p.2)
  have hW : AEMeasurable W (P.prod ν) :=
    measurable_fst.aemeasurable.prodMk
      (hK.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hMap : (P.prod ν).map W = P.prod M := by
    let K' := hK.mk K
    have heq : W =ᵐ[P.prod ν] Prod.map id K' := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hK.ae_eq_mk] with p hp
      simp [W, Prod.map, hp, K']
    rw [Measure.map_congr heq, ← Measure.map_prod_map P ν measurable_id hK.measurable_mk,
      Measure.map_id]
    rw [show M = ν.map K from rfl, Measure.map_congr hK.ae_eq_mk]
  have hWZ : Integrable (fun p => Z (W p)^n) (P.prod ν) := by
    apply (integrable_map_measure (hZm.pow_const n).aestronglyMeasurable hW).mp
    rwa [hMap]
  apply hWZ.mono (hy.pow_const n).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCad,
    Measure.quasiMeasurePreserving_snd.ae heTop,
    Measure.quasiMeasurePreserving_snd.ae hcover] with p hp hpTop hpCov
  rcases heq : e p.2 with _ | t
  · exact (hpTop heq).elim
  · have hcT : t ≤ ((K p.2+1 : ℕ):ℝ≥0) := WithTop.coe_le_coe.mp (by
      have hT : e p.2 = (t : WithTop ℝ≥0) := heq
      rwa [← hT])
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2} = Iic t := by
      rw [show e p.2 = (t : WithTop ℝ≥0) from heq]
      exact Set.ext fun _ => WithTop.coe_le_coe
    have hYt : Y p = sSup (U p.1 '' Iic t) := by
      change sSup (U p.1 '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2}) = _
      rw [hset]
    have hZt : Z (W p) = max (sSup (U p.1 '' Iic ((K p.2+1:ℕ):ℝ≥0))) 0 := by
      change max (G (U p.1, (((K p.2+1:ℕ):ℝ≥0):WithTop ℝ≥0))) 0 = _
      rw [hGgeom _ (hG0 p.1) (fun u => (hp u).1) (hBdd p.1 hp)]
    have hpos : 0 ≤ Y p := by
      rw [hYt]
      exact le_csSup (hBdd p.1 hp t) ⟨0,show (0 : ℝ≥0) ≤ t from zero_le,hG0 p.1⟩
    have hZpos : 0 ≤ Z (W p) := le_max_right _ _
    rw [Real.norm_of_nonneg (pow_nonneg hpos _), Real.norm_of_nonneg (pow_nonneg hZpos _)]
    apply pow_le_pow_left₀ hpos
    rw [hYt,hZt]
    have hne : (U p.1 '' Iic t).Nonempty := ⟨0,0,show (0 : ℝ≥0) ≤ t from zero_le,hG0 p.1⟩
    exact (csSup_le_csSup (hBdd p.1 hp _) hne
      (Set.image_mono (Iic_subset_Iic.mpr hcT))).trans (le_max_left _ _)
