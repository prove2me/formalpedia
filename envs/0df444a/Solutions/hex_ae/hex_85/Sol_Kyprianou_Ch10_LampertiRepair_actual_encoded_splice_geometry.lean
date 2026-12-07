-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_encoded_splice_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:01:31.556672+00:00
-- url     : https://prove2.me/submissions/b3764d2d-76e0-498a-ac6e-df305008fe79

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_47.hex_a4.Thm_Kyprianou_Ch10_LampertiRepair_joint_measurability_of_independent_splice_path

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (U : Time → Ω → Mass) (hU : Measurable (fun u : Time × Ω => U u.1 u.2))
    (X : Time → ξ → ℝ) (hX : Measurable (fun u : Time × ξ => X u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (L : Ω → Mass) (hL : Measurable L)
    (hUcem : ∀ w (a b : Time), a ≤ b → U a w = ⊤ → U b w = ⊤)
    (hZero : ∀ w (t : Time), L w ≠ ⊤ → U t w ≠ ⊤) :
    let V (t : Time) (p : Ω × ξ) :=
      if L p.1 < (t : Mass) then
        let d := t - (L p.1).toNNReal
        encodeKilled (Killing.atLifetime X ζ d p.2)
      else
        if U t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((U t p.1).toReal,0)
    Measurable (fun u : Time × (Ω × ξ) => V u.1 u.2) ∧
    (∀ t p, (V t p).2 = 0 ∨ V t p = (0,1)) ∧
    (∀ a b : Time, a ≤ b → {p | (V b p).2 = 0} ⊆ {p | (V a p).2 = 0}) ∧
    (∀ q : Time, 0 < q → ∀ t p,
      (if (V t p).2 = 0 then Real.exp (-((q : ℝ) * (V t p).1)) else 0) =
        if L p.1 < (t : Mass) then
          let d := t - (L p.1).toNNReal
          if (d : Mass) < ζ p.2 then Real.exp (-((q : ℝ) * X d p.2)) else 0
        else
          (expNegMass q (U t p.1)).toReal) := by
  let A (u : Time × Ω) := if U u.1 u.2 = ⊤ then ((0,1) : ℝ × ℝ) else ((U u.1 u.2).toReal,0)
  let D (u : Time × ξ) := encodeKilled (Killing.atLifetime X ζ u.1 u.2)
  let V (t : Time) (p : Ω × ξ) := if L p.1 < (t : Mass) then
    D (t - (L p.1).toNNReal,p.2) else A (t,p.1)
  have hA : Measurable A := measurable_const.piecewise (hU (measurableSet_singleton ⊤))
    (hU.ennreal_toReal.prodMk measurable_const)
  have eqD (u : Time × ξ) : D u = if (u.1 : Mass) < ζ u.2 then (X u.1 u.2,0) else (0,1) := by
    by_cases h : (u.1 : Mass) < ζ u.2 <;> simp [D,Killing.atLifetime,encodeKilled,h]
  have hD : Measurable D := by
    rw [show D = _ from funext eqD]
    exact (hX.prodMk measurable_const).piecewise
      (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst)
        (hζ.comp measurable_snd)) measurable_const
  refine ⟨Kyprianou.Ch10.LampertiRepair.joint_measurability_of_independent_splice_path A D L hA hD hL,?_,?_,?_⟩
  · intro t p
    change (V t p).2 = 0 ∨ V t p = (0,1)
    dsimp only [V]
    split <;> simp only [A,eqD] <;> split <;> simp
  · intro a b hab p
    change (V b p).2 = 0 → (V a p).2 = 0
    intro hb
    by_cases hB : L p.1 < (b : Mass)
    · have hLfin := ne_top_of_lt hB
      have hbAlive : ((b - (L p.1).toNNReal : Time) : Mass) < ζ p.2 := by
        by_contra hb'
        change (if L p.1 < (b : Mass) then D (b - (L p.1).toNNReal,p.2) else A (b,p.1)).2 = 0 at hb
        rw [if_pos hB,eqD,if_neg hb'] at hb
        exact one_ne_zero hb
      by_cases hAa : L p.1 < (a : Mass)
      · have haAlive :
            ((a - (L p.1).toNNReal : Time) : Mass) < ζ p.2 :=
          (ENNReal.coe_le_coe.mpr (tsub_le_tsub_right hab _)).trans_lt hbAlive
        change (if L p.1 < (a : Mass) then D (a-(L p.1).toNNReal,p.2) else A (a,p.1)).2 = 0
        rw [if_pos hAa,eqD,if_pos haAlive]
      · simp [V,hAa,A,hZero p.1 a hLfin]
    · have hAa : ¬ L p.1 < (a : Mass) := fun h =>
        hB (h.trans_le (ENNReal.coe_le_coe.mpr hab))
      have hUb : U b p.1 ≠ ⊤ := by
        by_contra h
        simp [V,hB,A,h] at hb
      have hUa : U a p.1 ≠ ⊤ := fun h => hUb (hUcem p.1 a b hab h)
      simp [V,hAa,A,hUa]
  · intro q hq t p
    change (if (V t p).2 = 0 then Real.exp (-((q : ℝ) * (V t p).1)) else 0) = _
    by_cases h : L p.1 < (t : Mass)
    · let d := t - (L p.1).toNNReal
      have hv : V t p = if (d : Mass) < ζ p.2 then (X d p.2,0) else (0,1) :=
        (if_pos h).trans (eqD (d,p.2))
      rw [hv,if_pos h]
      change (if (if (d : Mass) < ζ p.2 then (X d p.2,0) else (0,1)).2 = 0 then
        Real.exp (-((q : ℝ) * (if (d : Mass) < ζ p.2 then (X d p.2,0) else (0,1)).1)) else 0) = _
      by_cases hk : (d : Mass) < ζ p.2
      · rw [if_pos hk,if_pos hk]
        simp [d]
      · rw [if_neg hk,if_neg hk]
        simp [d]
    · by_cases hU' : U t p.1 = ⊤
      · simp [V,A,h,hU',expNegMass,hq.ne']
      · simp [V,A,h,hU',expNegMass,hq.ne',ENNReal.toReal_ofReal (Real.exp_nonneg _)]
