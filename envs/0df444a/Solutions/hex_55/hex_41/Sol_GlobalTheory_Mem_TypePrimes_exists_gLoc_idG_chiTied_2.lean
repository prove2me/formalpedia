-- Prove2me | solution 2 for GlobalTheory.Mem.TypePrimes.exists_gLoc_idG_chiTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:10.941272+00:00
-- url     : https://prove2.me/submissions/cd49bf37-b181-4d46-9a3d-7c9e8550e857

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Theorems.hex_b5.hex_51.Thm_GlobalTheory_Mem_TypePrimes_exists_gLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr
  GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.TypePrimes
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X →
    ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)),
    ∃ (G : GLoc (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (I.rec7 l Z).host.g),
      I.IdG l Z G ∧ CharacterCompatible G B.R.m := by
  intro B X I hI _ l Z
  have hf : 0 < B.fields.f := by
    unfold Fields.f
    rw [Fintype.card_pos_iff]
    by_contra h
    have h1 := B.fields_f
    unfold Fields.f at h1
    rw [not_nonempty_iff] at h
    rw [Fintype.card_eq_zero] at h1
    unfold Ranks.f Ranks.n at h1
    have := B.R.ord_pos
    omega
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_gLoc I.Ch hf l.pr hI.ch_ok B.sp.cm B.embLL (I.rec7 l Z).nd.g_split
  exact ⟨G, ⟨h1, h2, h3⟩, h4⟩
end GlobalTheory.Mem.TypePrimes
