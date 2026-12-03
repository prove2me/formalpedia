-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Qx6.double_sign_sum_reindex_ordered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:38.6526+00:00
-- url     : https://prove2.me/submissions/875a849e-90dc-41c6-bf47-75609f8cf12f

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_b2.hex_22.Thm_Formalism_FourierDecayAlt_P_Qx6_sg_pairs
import Theorems.hex_99.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx6_sign_pair_of_lt
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.FourierDecayAlt.Q
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {R M : Type*} [CommRing R] [AddCommGroup M] {m : ℕ} (β β' a a' : Fin m → R)
    (Λ : Fin m → Fin m → Fin m → Fin m → R →+ M) :
    (∑ w, ∑ w', ∑ x, ∑ x', if w ≠ w' ∧ x ≠ x' then Λ (min w w') (max w w') (min x x') (max x x')
        (((sg2 w w' * sg2 x x' : ℤ) : R) * (β w * β' w' * (a x * a' x'))) else 0) =
      ∑ i, ∑ i', ∑ j, ∑ j', if i < i' ∧ j < j' then Λ i i' j j'
        ((-1) ^ (i.val + i'.val + j.val + j'.val) * (β i * β' i' - β i' * β' i) * (a j * a' j' - a j' * a' j))
        else 0 := by
  classical
  set T : Fin m → Fin m → Fin m → Fin m → M := fun w w' x x' => Λ (min w w') (max w w') (min x x') (max x x')
    (((sg2 w w' * sg2 x x' : ℤ) : R) * (β w * β' w' * (a x * a' x'))) with hT
  have hL : (∑ w, ∑ w', ∑ x, ∑ x', if w ≠ w' ∧ x ≠ x' then T w w' x x' else 0) =
      ∑ w, ∑ w', if w ≠ w' then ∑ x, ∑ x', (if x ≠ x' then T w w' x x' else 0) else 0 := by
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    by_cases h : w = w'
    · simp [h]
    · simp [h]
  have hI : ∀ w w' : Fin m, (∑ x, ∑ x', if x ≠ x' then T w w' x x' else 0) =
      ∑ j, ∑ j', if j < j' then T w w' j j' + T w w' j' j else 0 := fun w w' => sg_pairs (T w w')
  rw [hL]
  simp_rw [hI]
  rw [sg_pairs (fun w w' => ∑ j, ∑ j', if j < j' then T w w' j j' + T w w' j' j else 0)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  by_cases hi : i < i'
  · rw [if_pos hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hj : j < j'
    · rw [if_pos hj, if_pos hj, if_pos ⟨hi, hj⟩]
      obtain ⟨si1, si2⟩ := sign_pair_of_lt hi
      obtain ⟨sj1, sj2⟩ := sign_pair_of_lt hj
      simp only [hT, min_eq_left hi.le, max_eq_right hi.le, min_eq_right hi.le, max_eq_left hi.le,
        min_eq_left hj.le, max_eq_right hj.le, min_eq_right hj.le, max_eq_left hj.le, si1, si2, sj1, sj2]
      simp only [← map_add]
      congr 1
      push_cast
      ring
    · rw [if_neg hj, if_neg hj, if_neg (fun h => hj h.2)]
      simp
  · rw [if_neg hi]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_).symm
    rw [if_neg (fun h => hi h.1)]
end Formalism.FourierDecayAlt.P.Qx6
