-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.lamD_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:23.833624+00:00
-- url     : https://prove2.me/submissions/b554ebdc-06c9-4daf-aeb1-af36bcfb3e16

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Theorems.hex_ce.hex_d6.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_blocks_pEl
import Theorems.hex_42.hex_5f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_extendedCharacter_units
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {r c : ℕ} {J : Subgroup (GL (Fin (r + c)) (Cv v))}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
theorem _root_.solution (δ : (Cv v)ˣ →* ℂˣ) (m : GL (Fin c) (Cv v)) :
    lamD v δ (blk v r m) = δ (GeneralLinearGroup.det m) := by
  rw [lamD, blk, (blocks_pEl _ _ _).2.2.2, ← extendedCharacter_units]; rfl
end CompanionTheory.D.Upq.DoubleCosetLemmas
