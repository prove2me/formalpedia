-- Prove2me | solution 1 for Mata2024.Bridges.singleRawPolicyVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:51.648148+00:00
-- url     : https://prove2.me/submissions/133c1569-d51d-4662-b3f3-89c44c7e6401

import Theorems.hex_eb.hex_4b.Thm_Mata2024_Bridges_singlePolicyPrefixVersion
import Theorems.hex_f8.hex_3c.Thm_Mata2024_Bridges_rawStrictDyadicEvaluation
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (A : ℝ≥0→Ω→ℝ) (hA : Adapted F A)
    (hC : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ) → ℝ, (∀ t, Measurable (G t)) ∧
      (∀ t, ∀ᵐ ω ∂P, G t (fun s => M.X s.val ω) = A t ω) ∧
      ∃ V : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable V ∧
        (∀ (t : ℝ≥0) (Y : ℝ≥0→ℝ),
          V (t,Y) = limUnder atTop (fun n => G (d n (C n t)) (fun s => Y s.val))) ∧
        ∀ᵐ ω ∂P, ∀ t, V (t,fun s => M.X s ω) = A t ω := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  obtain ⟨G,hmG,hEq⟩ := Mata2024.Bridges.singlePolicyPrefixVersion P F M A hA
  let K (t : ℝ≥0) (Y : ℝ≥0→ℝ) := G t (fun s => Y s.val)
  have hmK (t : ℝ≥0) : Measurable (K t) := (hmG t).comp
    (measurable_pi_lambda _ (fun s : Iic t => measurable_pi_apply s.val))
  let V (p : ℝ≥0×(ℝ≥0→ℝ)) := limUnder atTop (fun n => K (d n (C n p.1)) p.2)
  have hmV : Measurable V := Mata2024.Bridges.rawStrictDyadicEvaluation K hmK
  refine ⟨G,hmG,fun t => Filter.EventuallyEq.symm (hEq t),V,hmV,fun _ _ => rfl,?_⟩
  have H : ∀ᵐ ω ∂P, ∀ n k : ℕ,
      A (d n k) ω = G (d n k) (fun s => M.X s.val ω) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => hEq (d n k)))
  filter_upwards [H,hC] with ω ho hc
  intro t
  have E (n : ℕ) : K (d n (C n t)) (fun s => M.X s ω) = A (d n (C n t)) ω :=
    (ho n (C n t)).symm
  have ht := (Mata2024.Bridges.strictDyadicApproximants).2 t
  have Ht : Tendsto (fun n => d n (C n t)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.2,Eventually.of_forall (fun n => (ht.1 n).le)⟩
  have hv := ((hc t).tendsto.comp Ht).limUnder_eq
  simpa only [V,E,Function.comp_def] using hv
