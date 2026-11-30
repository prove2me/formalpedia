-- Prove2me | solution 1 for GlobalTheory.Published.LocalLanglandsGL.exists_recLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:02.233685+00:00
-- url     : https://prove2.me/submissions/f9030d6a-0720-4091-bff3-7035a1cdfd37

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
import Definitions.hex_19.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FixedNeBotOfEquiv_e36500a4a0ecb708
import Theorems.hex_ee.hex_28.Thm_GlobalTheory_LocLanglands_IsRec_recLaws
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.SplitRead
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.LocLanglands
namespace _root_.GlobalTheory.Published.LocalLanglandsGL
theorem _root_.solution (H : GlobalTheory.Published.LocalLanglandsGL) (h : IsPlaceOver A w) :
    ∃ rc : ∀ n, Irr (w.adicCompletion E) n → WD h, RecLaws rc :=
  let ⟨_, hrc, _⟩ := H.1 E Ω A w h
  ⟨_, hrc.recLaws⟩
end _root_.GlobalTheory.Published.LocalLanglandsGL
end GlobalTheory.LocLanglands
