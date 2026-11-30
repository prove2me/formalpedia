-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.qminor_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:24:18.109202+00:00
-- url     : https://prove2.me/submissions/e420336d-0377-4da0-ba92-b6343be5924a

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_1c.hex_cd.Thm_PositivityTheory_UnitaryDecomposition_Com_prod_bd
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {E : Fin n → Fin n → Module.End ℂ V}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution {t : ℕ} {v : V} {M R : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hW : ∀ W : List (Fin n × Fin n), W.length ≤ t → ‖(W.map fun p => E p.1 p.2).prod v‖ ≤ M ^ W.length * ‖v‖)
    (a b : Fin t → Fin n) (u : ℂ) (hu : ∀ k : Fin t, ‖u - (k : ℂ)‖ ≤ R) :
    ‖qminor E a b u v‖ ≤ t.factorial * ((R + M) ^ t * ‖v‖) := by
  unfold qminor
  rw [LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R + M) ^ t * ‖v‖) fun σ _ => ?_).trans ?_)
  · have h := prod_bd hR hM hW (List.ofFn fun k : Fin t => (u - (k : ℂ), a (σ k), b k))
      (fun p hp => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp; exact hu k) [] (by simp)
    simp only [List.map_ofFn, List.map_nil, List.prod_nil, List.length_ofFn, List.length_nil, pow_zero, mul_one,
      Module.End.one_apply] at h
    rw [Module.End.mul_apply, Module.End.intCast_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · simpa [Function.comp_def] using h
    · simpa [Function.comp_def] using h
  · simp [Fintype.card_perm]
end PositivityTheory.UnitaryDecomposition.Com
