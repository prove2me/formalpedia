-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.bcSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:10:54.92352+00:00
-- url     : https://prove2.me/submissions/25f1c11f-fcd7-4ab0-86b4-dacb7d13782d

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan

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
theorem _root_.solution : StatBcSpan := by
  intro O O' _ _ _ X T
  let φ : (X → O) →+* (X → O') := (algebraMap O O').compLeft X
  have h1 : ((fun f : X → O => algebraMap O O' ∘ f) '' (T : Set (X → O))) =
      ((T.toSubsemiring.toSubmonoid.map φ.toMonoidHom : Submonoid (X → O')) : Set (X → O')) := rfl
  have h2 := Algebra.adjoin_eq_span O' ((fun f : X → O => algebraMap O O' ∘ f) '' (T : Set (X → O)))
  have h3 : (bcT O' T : Set (X → O')) = (Subalgebra.toSubmodule (bcT O' T) : Set (X → O')) := rfl
  rw [h3]
  unfold bcT
  rw [h2, h1, Submonoid.closure_eq]
end Formalism.RepresentationBoundsCohomology.ringDataObjects
