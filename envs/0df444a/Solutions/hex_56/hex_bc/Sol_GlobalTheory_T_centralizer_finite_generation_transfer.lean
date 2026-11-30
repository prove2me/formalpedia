-- Prove2me | solution 1 for GlobalTheory.T.centralizer_finite_generation_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:28:34.304784+00:00
-- url     : https://prove2.me/submissions/fc916fd4-ac13-471f-859f-240571e47f5c

import Mathlib
import Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionEmbeddingBaseChange
import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteGenerationTransfer
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c2.hex_fd.Thm_GlobalTheory_CentProd_centralizer_fg_of_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (A : Subring R) (B : Subring S), (∀ x : R, x ∈ A ↔ ∀ i, e x i ∈ B) →
    (∀ N : GL (Fin n) S, N.val.charpoly.Separable → ∃ G : Finset (GL (Fin n) S),
      (∀ g ∈ G, g ∈ Subgroup.centralizer {N}) ∧
      Subgroup.centralizer {N} ≤ Subgroup.closure ((G : Set (GL (Fin n) S)) ∪
        ((Subgroup.centralizer {N} ⊓ (GeneralLinearGroup.map (n := Fin n) B.subtype).range : Subgroup _) :
          Set (GL (Fin n) S)))) →
    ∀ N : GL (Fin n) R, N.val.charpoly.Separable → ∃ G : Finset (GL (Fin n) R),
      (∀ g ∈ G, g ∈ Subgroup.centralizer {N}) ∧
      Subgroup.centralizer {N} ≤ Subgroup.closure ((G : Set (GL (Fin n) R)) ∪
        ((Subgroup.centralizer {N} ⊓ (GeneralLinearGroup.map (n := Fin n) A.subtype).range : Subgroup _) :
          Set (GL (Fin n) R))) := by
  first | (exact @GlobalTheory.CentProd.centralizer_fg_of_pi) | (exact GlobalTheory.CentProd.centralizer_fg_of_pi) | (intros; apply GlobalTheory.CentProd.centralizer_fg_of_pi  <;> assumption)
end _root_.GlobalTheory.T
