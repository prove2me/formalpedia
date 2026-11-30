-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.bcLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:34:16.486937+00:00
-- url     : https://prove2.me/submissions/fbf65eac-1067-4985-b628-bc0e5a22232d

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_9e.hex_09.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_resConst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : StatBcLocal := by
  intro O O' _ _ _ _ _ _ X _ _ T hT
  have hres : ∀ f ∈ bcT O' T, ∀ x y : X,
      IsLocalRing.residue O' (f x) = IsLocalRing.residue O' (f y) := by
    intro f hf x y
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨f0, hf0, rfl⟩ := hf
      have h := resConst O X T hT f0 hf0 x y
      have h2 := congrArg (IsLocalRing.ResidueField.map (algebraMap O O')) h
      exact h2
    | algebraMap c => rfl
    | add f g _ _ hf hg => simp only [Pi.add_apply, map_add, hf, hg]
    | mul f g _ _ hf hg => simp only [Pi.mul_apply, map_mul, hf, hg]
  have : Algebra.IsIntegral O' (X → O') := inferInstance
  have : Algebra.IsIntegral (bcT O' T) (X → O') := Algebra.IsIntegral.tower_top O'
  have : FaithfulSMul (bcT O' T) (X → O') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have hloc : IsLocalHom (algebraMap (bcT O' T) (X → O')) := inferInstance
  obtain ⟨π⟩ := ‹Nonempty X›
  have hunit : ∀ a : bcT O' T, IsUnit (a.1 π) → IsUnit a := by
    intro a ha
    refine hloc.map_nonunit a ?_
    show IsUnit a.1
    rw [Pi.isUnit_iff]
    intro x
    have h1 : IsLocalRing.residue O' (a.1 x) ≠ 0 := by
      rw [hres a.1 a.2 x π]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ha
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h1
  have : Nontrivial (bcT O' T) := inferInstance
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a.1 π) with h | h
  · exact Or.inl (hunit a h)
  · exact Or.inr (hunit (1 - a) h)
end Formalism.RepresentationBoundsCohomology.ringDataObjects
