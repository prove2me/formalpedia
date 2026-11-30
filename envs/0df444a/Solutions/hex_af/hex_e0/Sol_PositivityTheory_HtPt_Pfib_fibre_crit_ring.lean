-- Prove2me | solution 1 for PositivityTheory.HtPt.Pfib.fibre_crit_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:32:18.462622+00:00
-- url     : https://prove2.me/submissions/3cff8d70-2d5b-47ad-b6ee-ebd3a6cd490c

import Mathlib
import Definitions.hex_f5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqBotOfFlatQuotientOfMapMaximalIdeal
import Definitions.hex_60.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PfibRing
import Theorems.hex_6a.hex_6b.Thm_PositivityTheory_HtPt_Pfib_lTensor_map_injective
import Theorems.hex_f7.hex_8e.Thm_PositivityTheory_HtPt_Pfib_flat_of_relationsLift_of_injective
import Theorems.hex_6b.hex_70.Thm_GlobalTheory_LocalFlat_relationsLift_of_square
import Theorems.hex_09.hex_39.Thm_GlobalTheory_ker_includeRight_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap IsLocalRing
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pfib
open GlobalTheory.LocalFlat
namespace PositivityTheory.HtPt.Pfib
theorem _root_.solution : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [IsLocalRing R] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing R] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap A B)], Module.Flat R B → (Algebra.TensorProduct.map (AlgHom.id R (IsLocalRing.ResidueField R)) (IsScalarTower.toAlgHom R A B)).toRingHom.Flat → Module.Flat A B := by
  intro R A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB h
  refine flat_of_relationsLift_of_injective B (I := (maximalIdeal R).map (algebraMap R A)) ?_ ?_
    (lTensor_map_injective _)
  · exact ((Ideal.map_mono (map_maximalIdeal_le _)).trans (map_maximalIdeal_le _)).trans
      (maximalIdeal_le_jacobson _)
  · refine relationsLift_of_square
      ((Algebra.TensorProduct.includeRight : A →ₐ[R] ResidueField R ⊗[R] A) :
        A →+* ResidueField R ⊗[R] A)
      ((Algebra.TensorProduct.includeRight : B →ₐ[R] ResidueField R ⊗[R] B) :
        B →+* ResidueField R ⊗[R] B) _
      (Algebra.TensorProduct.includeRight_surjective _ residue_surjective)
      (Algebra.TensorProduct.includeRight_surjective _ residue_surjective)
      (GlobalTheory.ker_includeRight_quotient A (maximalIdeal R)) ?_ ?_ h
    · rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
      exact GlobalTheory.ker_includeRight_quotient B (maximalIdeal R)
    · ext a
      simp
end PositivityTheory.HtPt.Pfib
