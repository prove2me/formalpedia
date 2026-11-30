-- Prove2me | solution 1 for UpperTheory.Esk.Fin0Aux.factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:57.746962+00:00
-- url     : https://prove2.me/submissions/0f73da26-3c85-4c41-9325-7fdb910a4cb7

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux
namespace UpperTheory.Esk.Fin0Aux
theorem _root_.solution {J : Type} (ν : Valuation ℂ ℝ≥0) (Λ : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ) (P : List J → Prop)
    (hP : ∀ W j, P W → P (W ++ [j])) (B : ℝ≥0) (hB : ∀ W, P W → ν (Λ fun s => (W.map s).prod) ≤ B) :
    ∀ (Fs : List (ℂ × J × ℂ)), (∀ f ∈ Fs, ν f.1 ≤ 1 ∧ ν f.2.2 ≤ 1) → ∀ W, P W →
      ν (Λ fun s => (W.map s).prod * (Fs.map fun f => f.1 * s f.2.1 + f.2.2).prod) ≤ B := by
  intro Fs
  induction Fs with
  | nil => intro _ W hW; simpa using hB W hW
  | cons f Fs ih =>
    intro hF W hW
    have hf := hF f List.mem_cons_self
    have hF' : ∀ g ∈ Fs, ν g.1 ≤ 1 ∧ ν g.2.2 ≤ 1 := fun g hg => hF g (List.mem_cons_of_mem _ hg)
    have e : (fun s : J → ℂ => (W.map s).prod * ((f :: Fs).map fun f => f.1 * s f.2.1 + f.2.2).prod) =
        f.1 • (fun s : J → ℂ => ((W ++ [f.2.1]).map s).prod * (Fs.map fun f => f.1 * s f.2.1 + f.2.2).prod) +
        f.2.2 • (fun s : J → ℂ => (W.map s).prod * (Fs.map fun f => f.1 * s f.2.1 + f.2.2).prod) := by
      funext s
      simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil,
        List.prod_nil, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * B := mul_le_mul' hf.1 (ih hF' _ (hP W _ hW))
        _ = B := one_mul B
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * B := mul_le_mul' hf.2 (ih hF' _ hW)
        _ = B := one_mul B
end UpperTheory.Esk.Fin0Aux
