-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.eThPsi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:06.518245+00:00
-- url     : https://prove2.me/submissions/8425125c-d963-4e32-99a9-bd2b8b4bf052

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_1f.hex_3e.Thm_Formalism_MainNotions_IntegralHeckeForms_map_baseChange_le
import Theorems.hex_b7.hex_fa.Thm_Formalism_MainNotions_IntegralHeckeForms_idempotent_image_le_invariants
import Theorems.hex_00.hex_3d.Thm_Formalism_MainNotions_IntegralHeckeForms_ThPsi_le
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (E : ExpDat Y) (hInt : IsotypicPartsInternalDirectSum Y E) (i : X.Tw) (hi : X.NonzeroIndexPlace i) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m)
    (b : Bool) (k : ℕ) (Q : Finset (PlE D.host)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ)
    (hTw : TwOK i k Q ψ) (Sg : Set (Y.Dat i j b)) (hSg : Sg ⊆ E.Dat0 i j b) :
    eThPsi Y i j b k Q ψ Sg ≤ ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k) :=
  (Submodule.map_mono (ThPsi_le Y E hInt i hi j hj b k Q ψ hTw Sg hSg)).trans
    (map_baseChange_le (X.Ok i k) (eO Y i j b) (idempotent_image_le_invariants Y i j b))
end Formalism.MainNotions.IntegralHeckeForms
