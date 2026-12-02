-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.AO_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:42.241642+00:00
-- url     : https://prove2.me/submissions/1d27f3ad-bb55-4b5c-b761-06961297ec36

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_df.hex_95.Thm_Formalism_MainNotions_IntegralHeckeForms_natCard_codeWordStages_finiteGroup_eq
import Theorems.hex_c4.hex_34.Thm_Formalism_MainNotions_IntegralHeckeForms_mem_typeSubspace_iff_unipotent_character
import Theorems.hex_02.hex_fa.Thm_Formalism_MainNotions_IntegralHeckeForms_mem_invariant_forms
import Theorems.hex_1d.hex_0a.Thm_Formalism_MainNotions_IntegralHeckeForms_AO_eq_asAlgebraHom
import Theorems.hex_7f.hex_37.Thm_Formalism_IrreducibleCountingLemmas_TW_truncation_operator_holds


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
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) [CharZero (FractionRing (X.O i))]
    (hst : ∀ g, (Y.Bsup i j b).map ((Y.actG i j b g).toLinearMap.restrictScalars (X.O i)) ≤ Y.Bsup i j b)
    (x : Y.Fm i j b) (hx : x ∈ Mall Y i j b) :
    AO Y i j b x ∈ Mall Y i j b ∧ AO Y i j b x ∈ V0 Y i j b := by
  classical
  let _ : Fintype (G0g N) := Fintype.ofFinite _
  have hcard : Fintype.card (G0g N) = D.what₂.restRowsFiniteGroupCard := by
    rw [← Nat.card_eq_fintype_card, natCard_codeWordStages_finiteGroup_eq]
  have hxF : x ∈ Fm0 Y i j b := hx.2
  have cut := Formalism.IrreducibleCountingLemmas.TW.truncation_operator_holds (X.O i) (FractionRing (X.O i)) (G0g N) (Y.Fm i j b)
    (repG Y i j b) (Y.Bsup i j b) Y.U (Y.psiU i b) (Y.eAlg i b)
    (fun g v hv => hst g ⟨v, hv, rfl⟩) (Y.eAlg_idem i b) (Y.eAlg_central i b) x hx.1
    ((mem_typeSubspace_iff_unipotent_character Y x).1 hxF)
  rw [hcard, ← AO_eq_asAlgebraHom] at cut
  have hF : AO Y i j b x ∈ Fm0 Y i j b := (mem_typeSubspace_iff_unipotent_character Y _).2 cut.2.1
  exact ⟨⟨cut.1, hF⟩, (mem_invariant_forms Y _).2 ⟨hF, cut.2.2.1⟩⟩
end Formalism.MainNotions.IntegralHeckeForms
