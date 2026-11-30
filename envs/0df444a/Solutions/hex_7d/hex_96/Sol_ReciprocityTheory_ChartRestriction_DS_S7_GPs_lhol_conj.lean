-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.GPs.lhol_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:29:01.379132+00:00
-- url     : https://prove2.me/submissions/cc7aa6cb-f9dd-4c33-a797-fa27fc8e9460

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_b8.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPhi
import Definitions.hex_5b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.GPs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS.S7.GPs
theorem _root_.solution (A B : Matrix (Fin n) (Fin n) ℂ) (hAB : A * B = 1) (hBA : B * A = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (f : Matrix (Fin n) (Fin n) ℂ → E) (z : Matrix (Fin n) (Fin n) ℂ) :
    Lhol X (fun y => f (A * y * B)) z = Lhol (A * X * B) f (A * z * B) := by
  let L : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (conjLE A B hAB hBA).toContinuousLinearEquiv
  have h1 : (fun y => f (A * y * B)) = f ∘ L := rfl
  show fderiv ℂ (fun y => f (A * y * B)) z (X * z) = fderiv ℂ f (A * z * B) (A * X * B * (A * z * B))
  rw [h1]
  erw [L.comp_right_fderiv]
  show fderiv ℂ f (A * z * B) (A * (X * z) * B) = _
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B A, hBA, Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.DS.S7.GPs
