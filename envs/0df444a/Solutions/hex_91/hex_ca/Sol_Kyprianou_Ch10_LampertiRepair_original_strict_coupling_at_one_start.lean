-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_strict_coupling_at_one_start
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:26:46.031999+00:00
-- url     : https://prove2.me/submissions/c31c4ec5-544c-4f8a-b85d-288f4249ccd2

import Theorems.hex_02.hex_66.Thm_Kyprianou_Ch10_LampertiRepair_restored_driver_strict_cut_matches_source
import Theorems.hex_ab.hex_68.Thm_Kyprianou_Ch10_LampertiRepair_restored_external_seam_cadlag
import Theorems.hex_ee.hex_11.Thm_Kyprianou_Ch10_LampertiRepair_original_restored_path_joint_law
import Theorems.hex_27.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_actual_restored_path_joint_law
import Theorems.hex_eb.hex_da.Thm_Kyprianou_Ch10_LampertiRepair_killing_seam_restore_path
import Theorems.hex_4d.hex_4e.Thm_Kyprianou_Ch10_LampertiRepair_original_spliced_trace_has_both_seam_limits
import Theorems.hex_d1.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_genuine_killed_trace_left_tests
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (R : Levy.PositiveJumpPaths D) (hR : Levy.HasLevyLaw R) (x : ℝ)
    (E : Measure Mass) [IsProbabilityMeasure E] (hPosE : ∀ᵐ c ∂E, c ≠ 0)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → Time → ℝ × ℝ)
    (hF : Measurable F)
    (hLaw : P.map F = ((R.law x).prod E).map (fun p (t : Time) =>
      if (t : Mass) < p.2 then (R.path t p.1,(0 : ℝ)) else (0,1)))
    (bad cem : (Time → ℝ × ℝ) → Mass) (hb : Measurable bad) (hc : Measurable cem)
    (hRay : ∀ (p : Time → ℝ × ℝ) (c : Mass),
      (∀ t : Time, (p t).2 ≠ 0 ↔ c ≤ (t : Mass)) → cem p = c)
    (hBadRef : ∀ (p : D × Mass),
      bad (fun (t : Time) => if (t : Mass) < p.2 then (R.path t p.1,0) else (0,1)) =
        min (Levy.firstStrictNegative R.path p.1) p.2)
    (seam : (Time → ℝ × ℝ) → ℝ) (hm : Measurable seam)
    (hSeam : ∀ (f : Time → ℝ) (s : Time) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : Time) : ℝ × ℝ := if t < s then (f t,0) else (0,1)
      cem p = (s : Mass) → seam p = v)
    (hNoJump : ∀ a : Time, 0 < a → ∀ᵐ w ∂R.law x,
      Tendsto (fun t => R.path t w) (𝓝[<] a) (𝓝 (R.path a w)))
    (hPast : ∀ a : Time, IndepFun (fun w t => R.path (min t a) w)
      (fun w t => R.path (a+t) w - R.path a w) (R.law x))
    (hFuture : ∀ a : Time, (R.law x).map (fun w t => R.path (a+t) w - R.path a w) =
      (R.law 0).map (fun w t => R.path t w))
    (hJoint : Measurable (fun p : Time × D => R.path p.1 p.2))
    (u : Ω → Mass) (Z : Ω → Bool) (f g : Ω → Time → ℝ)
    (hGeom : ∀ᵐ w ∂P,
      bad (F w) = u w ∧
      (Z w = false → cem (F w) = u w) ∧ u w ≤ cem (F w) ∧
      (Z w = true → u w ≠ ⊤ → 0 < u w ∧ u w < cem (F w)) ∧ 0 < cem (F w) ∧
      ∀ t : Time, (t : Mass) < cem (F w) →
        (F w t).1 = if Z w = true ∧ u w ≤ (t : Mass) then g w (t-(u w).toNNReal) else f w t)
    (hLocal : ∀ᵐ w ∂P,
      (∀ t : Time, (t : Mass) < u w → ContinuousWithinAt (f w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (g w) (Ici t) t) ∧ (g w 0 = 0) ∧
      ∃ (lf lg : Time → ℝ),
        (∀ t : Time, 0 < t → (t : Mass) < u w →
          Tendsto (f w) (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f w t) ∧
        ∀ t : Time, 0 < t → Tendsto (g w) (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g w t)
    (Y : Ω → Time → Option ℝ)
    (hSource : ∀ᵐ w ∂P,
      (∀ t : Time, F w t = if (t : Mass) < cem (F w) then ((F w t).1,0) else (0,1)) ∧
      bad (F w) =
        sInf {t : Mass | t ≠ ⊤ ∧ ((F w t.toNNReal).2 ≠ 0 ∨ (F w t.toNNReal).1 < 0)} ∧
      ∀ t : Time, encodeKilled (Y w t) =
        if (t : Mass) < bad (F w) then F w t else (0,1)) :
    let Q := P.prod (R.law 0)
    ∃ (X : Time → (Ω × D) → ℝ) (ζ : Ω × D → Mass),
      (∀ t, Measurable (X t)) ∧ Measurable ζ ∧
      Q.map (fun p => (ζ p,fun t => X t p)) = E.prod ((R.law x).map (fun w t => R.path t w)) ∧
      (∀ᵐ p ∂Q, (∀ t, ContinuousWithinAt (fun s => X s p) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => X s p) (𝓝[<] t) (𝓝 l) ∧ l ≤ X t p) ∧
      ∀ᵐ p ∂Q, ∀ t : Time,
        Killing.atLifetime X (Killing.firstLifetime (Levy.firstStrictNegative X) ζ) t p = Y p.1 t := by
  let Rₓ := R.law x
  let R₀ := R.law 0
  let Q := P.prod R₀
  letI : IsProbabilityMeasure Rₓ := R.probability x
  letI : IsProbabilityMeasure R₀ := R.probability 0
  let G (p : D × Mass) (t : Time) : ℝ × ℝ := if (t : Mass) < p.2 then (R.path t p.1,0) else (0,1)
  have hcG (p : D × Mass) : cem (G p) = p.2 := by
    apply hRay
    intro t
    by_cases h : (t : Mass) < p.2
    · simp [G,h,not_le_of_gt h]
    · simp [G,h,le_of_not_gt h]
  have hbG (p : D × Mass) : bad (G p) = min (Levy.firstStrictNegative R.path p.1) p.2 :=
    hBadRef p
  have hG : Measurable G := by
    apply measurable_pi_lambda
    intro t
    exact (((R.coordinate_measurable t).comp measurable_fst).prodMk measurable_const).piecewise
      (measurableSet_lt measurable_const measurable_snd) measurable_const
  have hRawTest (p : D × Mass) := Kyprianou.Ch10.LampertiRepair.genuine_killed_trace_left_tests R p.1 p.2 (hR.1 p.1)
    cem seam hSeam
  have hLive := Kyprianou.Ch10.LampertiRepair.original_spliced_trace_has_both_seam_limits P (Rₓ.prod E) F G
    hF.aemeasurable hG.aemeasurable hLaw bad cem hb hc seam hm u Z f g hGeom hLocal
      (fun p => (hbG p).trans_le ((min_le_right _ _).trans (hcG p).symm.le))
      (Eventually.of_forall fun p t h => (hRawTest p).1 t (h.trans_eq (hcG p)))
      (Eventually.of_forall fun p h₁ h₂ => by
        rw [hbG]
        exact (hRawTest p).2.1 (h₁.trans_eq (hbG p)) ((hbG p).symm.trans_lt (h₂.trans_eq (hcG p))))
      (Eventually.of_forall fun p h₁ h₂ => by
        rw [hcG]
        exact (hRawTest p).2.2 (hcG p) (h₁.trans_eq (hcG p)) ((hcG p) ▸ h₂))
  let Zraw (p : Time × D) := R.path p.1 p.2
  let restore (p : (Time → ℝ × ℝ) × D) (t : Time) :=
    if (t : Mass) < cem p.1 then (p.1 t).1 else
      seam p.1 + Zraw (t-(cem p.1).toNNReal,p.2)
  let X (t : Time) (p : Ω × D) := restore (F p.1,p.2) t
  let ζ (p : Ω × D) := cem (F p.1)
  have hJointRest := (Kyprianou.Ch10.LampertiRepair.killing_seam_restore_path cem hc seam hm Zraw hJoint).1
  have hRm : Measurable restore := measurable_fst.comp hJointRest
  have hXm (t : Time) : Measurable (X t) :=
    ((measurable_pi_apply t).comp hRm).comp ((hF.comp measurable_fst).prodMk measurable_snd)
  have hζ : Measurable ζ := hc.comp (hF.comp measurable_fst)
  let decode (p : (Time → ℝ × ℝ) × D) := (cem p.1,restore p)
  have hD : Measurable decode := (hc.comp measurable_fst).prodMk hRm
  have hTrue := Kyprianou.Ch10.LampertiRepair.actual_restored_path_joint_law Rₓ R₀ E R.path Zraw R.coordinate_measurable hJoint
    hPosE cem hc hRay seam hm hSeam hNoJump hPast hFuture
  have hJointLaw := Kyprianou.Ch10.LampertiRepair.original_restored_path_joint_law P Rₓ E R₀ F G decode hF hG hD hLaw _ hTrue
  have hInit0 : ∀ᵐ w ∂R₀, R.path 0 w = 0 :=
    (mem_ae_iff_prob_eq_one (R.coordinate_measurable 0 (measurableSet_singleton 0))).mpr (R.initial 0)
  have hReg : ∀ᵐ p ∂Q, (∀ t, ContinuousWithinAt (fun s => X s p) (Ici t) t) ∧
      ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => X s p) (𝓝[<] t) (𝓝 l) ∧ l ≤ X t p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hLive,Measure.quasiMeasurePreserving_snd.ae hInit0] with p hp h0
    obtain ⟨hl,⟨lf,hll⟩,hj⟩ := hp
    obtain ⟨hRight,ℓ,hLeft⟩ := Kyprianou.Ch10.LampertiRepair.restored_external_seam_cadlag (fun t => (F p.1 t).1) lf
      (fun t => R.path t p.2) (fun t => R.leftLimit t p.2) (ζ p) (seam (F p.1))
      hl hll hj (hR.1 p.2) (fun t ht => ⟨R.left_limit_correct p.2 t ht,R.no_negative_jump p.2 t ht⟩) h0
    exact ⟨hRight,fun t ht => ⟨ℓ t,hLeft t ht⟩⟩
  refine ⟨X,ζ,hXm,hζ,hJointLaw,hReg,?_⟩
  filter_upwards [hReg,Measure.quasiMeasurePreserving_fst.ae hSource] with p hpr hp
  obtain ⟨hRayF,hBadF,hCopy⟩ := hp
  have hw (t : Time) : F p.1 t = if (t : Mass) < ζ p then (X t p,0) else (0,1) := by
    rw [hRayF]
    by_cases h : (t : Mass) < ζ p
    · have hX' : X t p = (F p.1 t).1 := if_pos h
      rw [if_pos h,if_pos h,hX']
    · rw [if_neg h,if_neg h]
  have h := Kyprianou.Ch10.LampertiRepair.restored_driver_strict_cut_matches_source (fun t => X t p) (ζ p) (F p.1) (Y p.1)
    (bad (F p.1)) hpr.1 hw hBadF hCopy
  intro t
  have he : Levy.firstStrictNegative (fun s (_ : Unit) => X s p) () = Levy.firstStrictNegative X p := rfl
  change (if (t : Mass) < min (Levy.firstStrictNegative X p) (ζ p) then some (X t p) else none) = Y p.1 t
  simpa only [Killing.atLifetime,Killing.firstLifetime,he] using h t
