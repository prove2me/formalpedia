-- Prove2me | solution 1 for Noba2021.Bridges.modelCanonicalEpisodeSpecification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:15:15.908588+00:00
-- url     : https://prove2.me/submissions/7f8e7929-48ec-41b5-882c-2966795327c7

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3f.hex_41.Thm_Noba2021_Bridges_canonicalAlternatingEpisodeFacts
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_15.hex_5a.Thm_Noba2021_Bridges_initialLowerActualPrefix
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : 0<a) (U D : ℕ → Ω → WithTop ℝ≥0) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    U 0=firstAbove (lower M x) a →
    (∀ n, (∀ ω, U n ω=⊤ → D n ω=⊤) ∧ (∀ ω, D n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) →
    ∀ᵐ ω ∂P,
      let Y (t : ℝ) := if t<0 then 0 else x+M.X t.toNNReal ω
      let S (t : ℝ≥0) := LevyExtrema.SBA.runSup (fun u => -M.X u ω) t
      ∃ L R : StieltjesFunction ℝ,
        let Z (t : ℝ≥0) := Y t-L t+R t
        (∀ t<0,L t=0) ∧ (∀ t<0,R t=0) ∧
        (∀ t : ℝ≥0, L t=(barrier M a x).L t ω ∧ R t=(barrier M a x).R t ω) ∧
        (∀ t : ℝ≥0, Z t∈Icc 0 a) ∧
        (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<U 0 ω →
          L t=0 ∧ R t=max 0 (S t-x)) ∧
        (∀ (n : ℕ) (s : ℝ≥0), U n ω=(s:WithTop ℝ≥0) → Z s=a ∧ R s=leftLim R (s:ℝ) ∧
          ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<D n ω → R t=R s) ∧
        (∀ (n : ℕ) (s : ℝ≥0), D n ω=(s:WithTop ℝ≥0) → Z s=0 ∧ L s=leftLim L (s:ℝ) ∧
          ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<U (n+1) ω → L t=L s) := by
  dsimp only
  intro hInit h
  let π := barrier M a x
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hd := ae_all_iff.mpr (fun n => (h n).2.2.1)
  have hu := ae_all_iff.mpr (fun n => (h n).2.2.2)
  filter_upwards [hπ.1.2.2,hπ.2,M.levy.cadlag_ae,hd,hu] with ω ho hb hp hDo hUo
  let p (t : ℝ≥0) := M.X t ω
  let Q (t : ℝ≥0) := x+p t
  let Y (t : ℝ) := if t<0 then 0 else Q t.toNNReal
  let S := LevyExtrema.SBA.runSup (fun u => -p u)
  let δ (g : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup g t-g t) a ()
  let f (t : ℝ≥0) := max x (S t)+p t
  have hp0 : p 0=0 := congrFun M.levy.start_zero ω
  have hY : PathHyp Y a := Noba2021.Bridges.initialAtomPathHyp p hp x a ha
  obtain ⟨L,R,hL0,hR0,hLR,hB,hL,hR,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Q _ _ a ha.le ho.1 ho.2.1 ho.2.2.1
      ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hinit : U 0 ω=firstAbove (fun t (_ : Unit) => f t) a () := by
    exact congrFun hInit ω
  have hhD (n : ℕ) (s : ℝ≥0) (hs : U n ω=(s:WithTop ℝ≥0)) :
      D n ω=(s:WithTop ℝ≥0)+δ (fun t => p (s+t)-p s) := hDo n s hs
  have hhU (n : ℕ) (s : ℝ≥0) (hs : D n ω=(s:WithTop ℝ≥0)) :
      U (n+1) ω=(s:WithTop ℝ≥0)+δ (fun t => -(p (s+t)-p s)) := hUo n s hs
  have H := Noba2021.Bridges.canonicalAlternatingEpisodeFacts p hp hp0 x a ha L R
    (fun n => U n ω) (fun n => D n ω) hY hL0 hR0 hB hL hR hinit
    (fun n => (h n).1 ω) (fun n => (h n).2.1 ω) hhD hhU
  have H₀ := Noba2021.Bridges.initialLowerActualPrefix p hp hp0 x a ha L R hY hL0 hR0 hB hL hR
  refine ⟨L,R,hL0,hR0,hLR,fun t => hB t,fun t ht => ?_,H.1,H.2⟩
  rw [hinit] at ht
  have hh := H₀ t (by simpa only [Real.toNNReal_coe] using ht)
  simpa only [if_neg t.coe_nonneg.not_gt,Real.toNNReal_coe] using hh
