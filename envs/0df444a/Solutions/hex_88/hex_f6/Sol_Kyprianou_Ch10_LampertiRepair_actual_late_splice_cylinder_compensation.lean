-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_late_splice_cylinder_compensation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:59:52.492485+00:00
-- url     : https://prove2.me/submissions/1b9b12e7-7348-488a-82cb-822283ddf9d0

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.Integration
import Theorems.hex_62.hex_b9.Thm_Kyprianou_Ch10_LampertiRepair_actual_late_splice_compensation
import Theorems.hex_87.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_real_splice_time_conversion
import Theorems.hex_60.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_copy_joint_moments
import Theorems.hex_0a.hex_87.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_copy_compensated_section

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (U : Time → Ω → ℝ × ℝ)
    (L₀ : Ω → Mass) (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (Kreal : Time → Ω → ℝ) (H : ℝ × (Ω × ξ) → ℝ) (q : Time)
    (he : ∀ u : ℝ × (Ω × ξ), H u =
      if L₀ u.2.1 < (Real.toNNReal u.1 : Mass) then
        let t := Real.toNNReal (↑(Real.toNNReal u.1 - (L₀ u.2.1).toNNReal : Time))
        if (t : Mass) < ζ u.2.2 then Real.exp (-((q : ℝ) * X.path t u.2.2)) else 0
      else Kreal (Real.toNNReal u.1) u.2.1)
    (hHslice : ∀ w a b, Integrable (fun u : ℝ × ξ => H (u.1,(w,u.2)))
      ((volume.restrict (Ioc a b)).prod (X.law 0)))
    (a b : Time) (hab : a ≤ b) :
    let Q := X.law 0
    let V (t : Time) (p : Ω × ξ) :=
      if L₀ p.1 < (t : Mass) then encodeKilled
        (Killing.atLifetime X.path ζ (t-(L₀ p.1).toNNReal) p.2)
      else U t p.1
    let M (t : Time) (p : Ω × ξ) := H (t,p) - Mechanism.psi T q *
      (∫ u in (0:ℝ)..(t : ℝ), H (u,p))
    ∀ (I : Finset {r : Time // r ≤ a}) (B : {r : Time // r ≤ a} → Set (ℝ × ℝ)),
      (∀ r, MeasurableSet (B r)) →
      ∀ᵐ w ∂P, L₀ w < (a : Mass) →
        let C := {z : ξ | ∀ r ∈ I, V r.1 (w,z) ∈ B r}
        (∫ z in C,M b (w,z) ∂Q) = ∫ z in C,M a (w,z) ∂Q := by
  let Q := X.law 0
  letI : IsProbabilityMeasure Q := X.probability 0
  let ψ := Mechanism.psi T q
  let enc := U
  let D (t : Time) (z : ξ) := encodeKilled (Killing.atLifetime X.path ζ t z)
  let V (t : Time) (p : Ω × ξ) :=
    if L₀ p.1 < (t : Mass) then D (t-(L₀ p.1).toNNReal) p.2 else enc t p.1
  let G (u : ℝ × ξ) :=
    let t := Real.toNNReal u.1
    if (t : Mass) < ζ u.2 then Real.exp (-((q : ℝ) * X.path t u.2)) else 0
  have heG (u : ℝ × (Ω × ξ)) : H u =
      if L₀ u.2.1 < (Real.toNNReal u.1 : Mass) then
        G (((Real.toNNReal u.1 - (L₀ u.2.1).toNNReal : Time) : ℝ),u.2.2)
      else Kreal (Real.toNNReal u.1) u.2.1 := he u
  obtain ⟨_,hGt,hGJ⟩ := Kyprianou.Ch10.LampertiRepair.actual_killed_copy_joint_moments X hXJ ζ hζ T hExp q
  have hGc := Kyprianou.Ch10.LampertiRepair.actual_killed_copy_compensated_section X hX hXJ ζ hζ T hExp hI hK q
  dsimp only
  intro I B hB
  apply Eventually.of_forall
  intro w hw
  let l := (L₀ w).toNNReal
  have hfin := ne_top_of_lt hw
  have hla : l < a := ENNReal.coe_lt_coe.mp (by rwa [ENNReal.coe_toNNReal hfin])
  have hla' : (l : ℝ) < (a : ℝ) := NNReal.coe_lt_coe.mpr hla
  let a' := a-l
  let b' := b-l
  have ha' : (a' : ℝ) = (a : ℝ)-(l : ℝ) := NNReal.coe_sub hla.le
  have hb' : (b' : ℝ) = (b : ℝ)-(l : ℝ) := NNReal.coe_sub (hla.le.trans hab)
  let C := {z : ξ | ∀ r ∈ I, V r.1 (w,z) ∈ B r}
  have hdc (t : Time) (z : ξ) :
      D t z = if (t : Mass) < ζ z then (X.path t z,0) else (0,1) := by
    by_cases h : (t : Mass) < ζ z <;> simp [D,Killing.atLifetime,encodeKilled,h]
  have hC : MeasurableSet[MeasurableSpace.comap
    (fun z : ξ => fun i : {i : Time // i ≤ a'} => D i.1 z) inferInstance] C := by
    let repl (p : {r : Time // r ≤ a'} → ℝ × ℝ) (i : I) :=
      if L₀ w < (i.1.1 : Mass) then
        p ⟨i.1.1 - l,tsub_le_tsub_right i.1.2 _⟩ else enc i.1.1 w
    have hr : Measurable repl := by
      apply measurable_pi_lambda
      intro i
      by_cases h : L₀ w < (i.1.1 : Mass)
      · simpa only [repl,if_pos h] using
          (measurable_pi_apply (⟨i.1.1-l,tsub_le_tsub_right i.1.2 _⟩ : {r : Time // r ≤ a'}))
      · simpa only [repl,if_neg h] using
          (measurable_const : Measurable fun _ : {r : Time // r ≤ a'} → ℝ × ℝ => enc i.1.1 w)
    let C₀ := univ.pi (fun i : I => B i.1)
    have hC₀ : MeasurableSet C₀ := MeasurableSet.pi (Set.to_countable _) (fun i _ => hB i.1)
    refine ⟨repl ⁻¹' C₀,hr hC₀,?_⟩
    ext z
    constructor
    · intro hz r hr
      simpa [C₀,repl,V,l] using hz ⟨r,hr⟩ (mem_univ _)
    · intro hz i _
      simpa [C₀,repl,V,l] using hz i.1 i.2
  have hC' : MeasurableSet[MeasurableSpace.comap
    (fun z : ξ => fun i : {i : Time // i ≤ a'} =>
      if (i.1 : Mass) < ζ z then ((X.path i.1 z,0) : ℝ × ℝ) else (0,1)) inferInstance] C := by
    have e : (fun z : ξ => fun i : {i : Time // i ≤ a'} => D i.1 z) =
        fun z i => if (i.1 : Mass) < ζ z then (X.path i.1 z,0) else (0,1) :=
      funext fun z => funext fun i => hdc i.1 z
    rwa [e] at hC
  have hcopy := hGc a' b' (tsub_le_tsub_right hab _) C hC'
  change (∫ z in C,G ((b' : ℝ),z) - ψ * (∫ t in (a' : ℝ)..(b' : ℝ),G (t,z)) ∂Q) =
    ∫ z in C,G ((a' : ℝ),z) ∂Q at hcopy
  rw [ha',hb'] at hcopy
  have hshift : ∀ᵐ z ∂Q, ∀ u > (l : ℝ), H (u,(w,z)) = G (u-(l : ℝ),z) := by
    apply Eventually.of_forall
    intro z u hu
    obtain ⟨hcmp,hd⟩ := Kyprianou.Ch10.LampertiRepair.real_splice_time_conversion (L₀ w) hfin u (l.coe_nonneg.trans hu.le)
    rw [heG,if_pos (hcmp.mpr hu),hd]
    have hld : (l : ℝ) = (L₀ w).toReal := rfl
    rw [← hld,Real.coe_toNNReal _ (sub_nonneg.mpr hu.le)]
  have hHs (u : ℝ) : Integrable (fun z => H (u,(w,z))) Q := by
    simp only [heG]
    split
    · exact hGt _
    · exact integrable_const _
  exact Kyprianou.Ch10.LampertiRepair.actual_late_splice_compensation Q (fun u => H (u.1,(w,u.2))) G ψ (a : ℝ) (b : ℝ)
    (l : ℝ) a.coe_nonneg (NNReal.coe_le_coe.mpr hab) hla' C hHs (hHslice w) hGt (hGJ _ _) hshift hcopy
