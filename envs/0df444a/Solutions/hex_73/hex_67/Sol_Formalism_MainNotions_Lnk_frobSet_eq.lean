-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frobSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:39.761171+00:00
-- url     : https://prove2.me/submissions/04dc7fcb-5370-4722-834d-57a5f19c01c0

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_35.hex_b6.Thm_Formalism_MainNotions_LnkBr_fieldFacts
import Theorems.hex_39.hex_a7.Thm_Formalism_MainNotions_LnkBr_frob_unram
import Theorems.hex_65.hex_72.Thm_Formalism_MainNotions_LnkBr_inertia_unram
import Theorems.hex_2d.hex_43.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_fieldFacts
import Theorems.hex_47.hex_1d.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_frob_unram
import Theorems.hex_19.hex_98.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inertia_unram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br NumberField
  IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {p : ℕ} (h : Unram D p) {g : D.R.GG} (hg : g ∈ G.frobSet D p) : g = frob D p := by
  obtain ⟨P, hP, hL, σ, hσ, rfl⟩ := hg
  have h1 := ((fieldFacts D p h.1 P hP hL σ).2).1 hσ
  rw [inertia_unram D h, AddSubgroup.mem_bot, sub_eq_zero] at h1
  exact (tE D).injective (h1.trans (frob_unram D h).symm)
end Formalism.MainNotions.Lnk
