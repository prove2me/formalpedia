-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_parabolic_compact_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:20.685562+00:00
-- url     : https://prove2.me/submissions/9ddaecb2-e705-4381-b5bd-26223906c62f

import Mathlib
import Definitions.hex_11.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorization
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f1.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorizationStatement
import Theorems.hex_0a.hex_88.Thm_GlobalTheory_CompanionTheory_UGeo_iwasawa_psub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A → ∀ g : S7.UJ ε, ∃ (x : PSub ε A) (k : S7.KG ε), g = (x : S7.UJ ε) * (k : S7.UJ ε) := by
  first | exact @GlobalTheory.CompanionTheory.UGeo.iwasawa_psub | exact GlobalTheory.CompanionTheory.UGeo.iwasawa_psub | (intros; apply GlobalTheory.CompanionTheory.UGeo.iwasawa_psub <;> assumption)
end _root_.GlobalTheory.T
