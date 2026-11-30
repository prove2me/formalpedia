-- Prove2me | solution 1 for UpperTheory.V.CA.IsCL.of_isCO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:36:51.968283+00:00
-- url     : https://prove2.me/submissions/4a7bba9f-4955-4a79-b4e8-48d17e746a63

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.CA
namespace UpperTheory.V.CA
namespace IsCL
theorem _root_.solution (O R : Type) [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [Alg.IsCO O R] :
    IsCL O R := by
  refine ⟨inferInstance, UpperTheory.V.Alg.IsCO.complete (O := O), UpperTheory.V.Alg.IsCO.isLocalHom, ?_⟩
  refine Module.Finite.of_surjective (Algebra.linearMap O (ResidueField R)) ?_
  intro y
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := UpperTheory.V.Alg.IsCO.res_surj (O := O) r
  refine ⟨a, ?_⟩
  rw [Algebra.linearMap_apply, IsScalarTower.algebraMap_apply O R (ResidueField R),
    ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have h' := (maximalIdeal R).neg_mem ha
  rwa [neg_sub] at h'
end IsCL
end UpperTheory.V.CA
