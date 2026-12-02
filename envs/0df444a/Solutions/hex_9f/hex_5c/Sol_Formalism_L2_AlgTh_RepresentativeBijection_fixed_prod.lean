-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.fixed_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:48:39.574435+00:00
-- url     : https://prove2.me/submissions/9f441bf2-9e2b-46ba-8f99-2efab88ca957

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_ea.hex_1b.Thm_Formalism_L2_AlgTh_RepresentativeBijection_mem_prodSub
import Theorems.hex_3b.hex_14.Thm_Formalism_L2_AlgTh_RepresentativeBijection_opU_prod
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution {A : AddSubgroup (M → ℂ)} {α : (M → ℂ) → ℂ} {F : (M → ℂ) → ℂ} (hF : F ∈ fixedBy H α A) :
    (fun w => ∏ i, F (sl e i w)) ∈ fixedBy H' (fun x => ∏ i, α (sl e i x)) (prodSub e A) := by
  have hF' : ∀ x ∈ A, ∀ z, α x * opU H x F z = F z := hF
  show ∀ x ∈ prodSub e A, ∀ z, (∏ i, α (sl e i x)) * opU H' x (fun w => ∏ i, F (sl e i w)) z
    = ∏ i, F (sl e i z)
  intro x hx z
  rw [mem_prodSub] at hx
  rw [opU_prod (hHd := hHd), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hF' _ (hx i) _
end Formalism.L2.AlgTh.RepresentativeBijection
