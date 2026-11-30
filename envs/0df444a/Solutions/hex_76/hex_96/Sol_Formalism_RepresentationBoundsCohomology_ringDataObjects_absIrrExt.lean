-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.absIrrExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:01:35.824295+00:00
-- url     : https://prove2.me/submissions/d5c89733-59ce-4f84-b77e-9d7f391e3621

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_03.hex_bf.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_absIrr_of_span
import Theorems.hex_36.hex_8e.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_burnsideMat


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
theorem _root_.solution : StatAbsIrrExt := by
  intro k k' _ _ f n _ _ G _ ρ hρ
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨fun W _ => Or.inl (Subsingleton.elim _ _), fun M _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hspan := burnsideMat k n G ρ hρ
  have hmap : ∀ A ∈ Submodule.span k (Set.range ρ),
      A.map f ∈ Submodule.span k' (Set.range fun g => (ρ g).map f) := by
    intro A hA
    induction hA using Submodule.span_induction with
    | mem A hA => obtain ⟨g, rfl⟩ := hA; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => rw [Matrix.map_zero f f.map_zero]; exact Submodule.zero_mem _
    | add A B _ _ hA hB => rw [Matrix.map_add f f.map_add]; exact Submodule.add_mem _ hA hB
    | smul c A _ hA =>
      have h1 : (c • A).map f = f c • A.map f := by
        ext i j; simp
      rw [h1]; exact Submodule.smul_mem _ _ hA
  refine absIrr_of_span _ fun i j => ?_
  have h1 := hmap (Matrix.single i j (1 : k)) (hspan ▸ Submodule.mem_top)
  have h2 : (Matrix.single i j (1 : k)).map f = Matrix.single i j (1 : k') := by
    ext a b
    by_cases hab : i = a ∧ j = b <;> simp [hab]
  rwa [h2] at h1
end Formalism.RepresentationBoundsCohomology.ringDataObjects
