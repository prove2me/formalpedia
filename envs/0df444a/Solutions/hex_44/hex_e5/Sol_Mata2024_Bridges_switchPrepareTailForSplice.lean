-- Prove2me | solution 1 for Mata2024.Bridges.switchPrepareTailForSplice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:51.713672+00:00
-- url     : https://prove2.me/submissions/d6bacd63-7fe1-4cea-a6bf-e7c0cc4b4213

import Theorems.hex_d1.hex_67.Thm_Mata2024_Bridges_switchSuffixObserveFromActual
import Theorems.hex_50.hex_5b.Thm_Mata2024_Bridges_countableObservedPolicyFamily
import Theorems.hex_ce.hex_4a.Thm_Mata2024_Bridges_switchRestartMeasures
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (z : E→ℕ→ℝ) (ρ : E→ℕ→Policy Ω) (hρ : ∀ j n,switchAdmissible S j (z j n) (ρ j n)) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C₀ (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ (V : E→ℝ≥0×U→ℝ×E) (g h : E→ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (L R : E→ℕ→ℝ≥0×U→ℝ),
      (∀ j, Measurable (V j)) ∧ (∀ j n t, Measurable (g j n t)) ∧ (∀ j n t, Measurable (h j n t)) ∧
      (∀ j n, Measurable (L j n)) ∧ (∀ j n, Measurable (R j n)) ∧
      (∀ j n t u, L j n (t,u) = limUnder atTop (fun m => g j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) ∧
      (∀ j n t u, R j n (t,u) = limUnder atTop (fun m => h j n (d m (C₀ m t)) (fun s => V j (s.val,u)))) ∧
      (∀ j, ∀ᵐ ω ∂S.Pmap j, ∀ t,V j (t,P 0 ω) = (S.X t ω,S.H t ω)) ∧
      (∀ j, ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
        V j (t,P 1 ω) = (S.X (S.hold 0 ω+t) ω - S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω)) ∧
      (∀ j, ∀ᵐ ω ∂S.Pmap j, ∀ n t,
        L j n (t,P 0 ω) = (ρ j n).L t ω ∧ R j n (t,P 0 ω) = (ρ j n).R t ω) ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ n : ℕ,
        let j := S.state 1 ω
        let f (t : ℝ≥0) := L j n (t,P 1 ω)
        let g (t : ℝ≥0) := R j n (t,P 1 ω)
        Monotone f ∧ Monotone g ∧ 0 ≤ f 0 ∧ 0 ≤ g 0 ∧
          (∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t, ContinuousWithinAt g (Ici t) t) ∧
          ∀ t, 0 ≤ z j n+(V j (t,P 1 ω)).1-f t+g t := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let P (n : ℕ) (ω : Ω) : U :=
    (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
      fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let μ (j : E) := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let H (j : E) (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
  have he (j : E) := Mata2024.Bridges.switchSuffixObserveFromActual S hS i j
  choose V hmV hV hShift hCd using he
  obtain ⟨hmP,hmH,hLaw⟩ := Mata2024.Bridges.switchRestartMeasures S hS i
  have H' (j : E) : ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map (fun ω => (H j ω,P 1 ω)) =
      (μ j).prod ((S.Pmap j).map (P 0)) ∨ S.Pmap i {ω | S.state 1 ω = j} = 0 := by
    by_cases h : i ≠ j
    · exact Or.inl (hLaw j h)
    · right
      have hh := not_ne_iff.mp h
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho hω
      exact (ho.2.1 0).2 (hω.trans (hh.symm.trans ho.1.symm))
  have hs (j : E) := Mata2024.Bridges.countableObservedPolicyFamily S hS i j (z j) (ρ j) (hρ j)
    (V j) (hmV j) (P 0) (P 1) (hmP 0) (hV j) (hCd j)
    (fun ω => (H j ω,P 1 ω)) ((hmH j).prodMk (hmP 1)) (fun _ => rfl) (μ j) (H' j)
  choose g h L R hg hh hmL hmR hL hR hRead hPath using hs
  refine ⟨V,g,h,L,R,hmV,hg,hh,hmL,hmR,hL,hR,hV,hShift,hRead,?_⟩
  have he := ae_all_iff.mpr hPath
  exact he.mono (fun ω ho n => ho (S.state 1 ω) rfl n)
