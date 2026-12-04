-- Prove2me | solution 1 for GlobalTheory.RecT.isRecT_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:52.100912+00:00
-- url     : https://prove2.me/submissions/94dca1d0-427b-42b5-9608-fa37d8e459cc

import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Theorems.hex_01.hex_0b.Thm_GlobalTheory_RecT_lawsT_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RecT
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.RecT
theorem _root_.solution (rc : IrrGL (w.adicCompletion E) → WD h) : IsRecT h rc ↔ UpperTheory.Zero.LLC.IsRecT h rc :=
  ⟨fun ⟨a, ha, H⟩ => ⟨a, ha, (lawsT_iff a ha rc).1 H⟩, fun ⟨a, ha, H⟩ => ⟨a, ha, (lawsT_iff a ha rc).2 H⟩⟩
end GlobalTheory.RecT
