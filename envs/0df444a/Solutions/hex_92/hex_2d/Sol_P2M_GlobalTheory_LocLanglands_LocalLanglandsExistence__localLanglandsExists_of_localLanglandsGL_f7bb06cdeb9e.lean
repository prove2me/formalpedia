-- Prove2me | solution 1 for P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__localLanglandsExists_of_localLanglandsGL_f7bb06cdeb9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:18:34.624483+00:00
-- url     : https://prove2.me/submissions/e52aa1cb-0e40-4276-8ec5-21601a2c777b

import Mathlib
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_90.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsIrrWDLpZero_0c9cee1e39edfe19
import Theorems.hex_57.hex_f9.Thm_GlobalTheory_LocLanglands_IsRec_toLit
import Theorems.hex_47.hex_e9.Thm_GlobalTheory_LocLanglands_Laws_toLit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.Whittaker GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LocalLanglandsExistence₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.LocLanglands.LocalLanglandsExistence₂
theorem _root_.solution (H : GlobalTheory.Published.LocalLanglandsGL) : GlobalTheory.Published.LocalLanglandsExists :=
  fun E Ω _ _ _ _ _ A w h => let ⟨rc, hrc, _⟩ := H.1 E Ω A w h; ⟨rc, hrc.toLit⟩
end GlobalTheory.LocLanglands.LocalLanglandsExistence₂
