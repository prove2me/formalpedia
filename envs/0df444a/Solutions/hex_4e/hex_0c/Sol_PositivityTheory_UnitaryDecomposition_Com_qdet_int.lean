-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.qdet_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:12.775486+00:00
-- url     : https://prove2.me/submissions/e98b82de-5b1f-4542-a782-b0b846813c3c

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {n : ℕ}
    {E : Fin n → Fin n → Module.End ℂ V} {E' : Fin n → Fin n → Module.End ℂ V'} (f : V →ₗ[ℂ] V')
    (hf : ∀ a b x, f (E a b x) = E' a b (f x)) (u : ℂ) (x : V) : f (qdet E u x) = qdet E' u (f x) := by
  have tm : ∀ w a b y, f (Tm E w a b y) = Tm E' w a b (f y) := fun w a b y => by
    unfold Tm
    split_ifs <;> simp [Module.algebraMap_end_apply, hf]
  have hl : ∀ (L : List (ℂ × Fin n × Fin n)) y, f ((L.map fun p => Tm E p.1 p.2.1 p.2.2).prod y) =
      (L.map fun p => Tm E' p.1 p.2.1 p.2.2).prod (f y) := fun L y => by
    induction L with
    | nil => simp
    | cons p L ih => simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, tm, ih]
  unfold qdet qminor
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul]
  have := hl (List.ofFn fun k : Fin n => (u - (k : ℂ), σ k, k)) x
  simp only [List.map_ofFn] at this
  exact congrArg _ this
end PositivityTheory.UnitaryDecomposition.Com
