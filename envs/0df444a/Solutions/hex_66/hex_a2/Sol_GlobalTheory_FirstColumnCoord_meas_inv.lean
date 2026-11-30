-- Prove2me | solution 1 for GlobalTheory.FirstColumnCoord.meas_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:18:20.222717+00:00
-- url     : https://prove2.me/submissions/e2721bc5-04dc-4876-94f2-8be2221980b8

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
variable {X : Type} [MeasurableSpace X]
namespace GlobalTheory.FirstColumnCoord
theorem _root_.solution {j : ℕ} {A : X → Matrix (Fin j) (Fin j) ℂ} (hA : ∀ a b, Measurable fun p => A p a b) (a b) :
    Measurable fun p => (A p)⁻¹ a b := by
  have h0 : Measurable fun p => (fun a b => A p a b : Fin j → Fin j → ℂ) :=
    measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => hA a b
  have h1 : Continuous fun x : Fin j → Fin j → ℂ => (Matrix.of x).det :=
    Continuous.matrix_det (A := fun x : Fin j → Fin j → ℂ => Matrix.of x) continuous_id
  have h2 : Continuous fun x : Fin j → Fin j → ℂ => (Matrix.of x).adjugate a b :=
    (Continuous.matrix_adjugate (A := fun x : Fin j → Fin j → ℂ => Matrix.of x) continuous_id).matrix_elem a b
  have h3 := (h1.measurable.inv.mul h2.measurable).comp h0
  have : (fun p => (A p)⁻¹ a b) = fun p => ((A p).det)⁻¹ * (A p).adjugate a b := by
    funext g; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]; exact h3
end GlobalTheory.FirstColumnCoord
