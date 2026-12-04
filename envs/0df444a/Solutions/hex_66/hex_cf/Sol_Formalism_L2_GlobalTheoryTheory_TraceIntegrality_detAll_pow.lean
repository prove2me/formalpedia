-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.detAll_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:31.909469+00:00
-- url     : https://prove2.me/submissions/45a0e0f3-cd52-4c0b-86e4-3fbbb7a89263

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Theorems.hex_20.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_glChar_pow
import Theorems.hex_e3.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_chiAt_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution [CharZero K] (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) :
    LinearMap.det (rhoK lam g) ^ n =
      ∏ τ, ((g τ : Matrix (Fin n) (Fin n) K).det) ^ (wsum (lam τ) * (Module.finrank K (VV K lam) : ℤ)) := by
  have h1 : LinearMap.det (rhoK lam g) = ∏ τ, chiAt K lam τ (g τ) := by
    have h0 := Finset.map_noncommProd Finset.univ (fun i => Pi.mulSingle i (g i))
      (fun i _ j _ _ => Pi.mulSingle_apply_commute g i j) ((LinearMap.det : Module.End K (VV K lam) →* K).comp (rhoK lam))
    rw [Finset.noncommProd_mulSingle g, Finset.noncommProd_eq_prod] at h0
    exact h0
  rw [h1, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun τ _ => glChar_pow K (chiAt K lam τ) _ (chiAt_scalar K lam τ) (g τ)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
