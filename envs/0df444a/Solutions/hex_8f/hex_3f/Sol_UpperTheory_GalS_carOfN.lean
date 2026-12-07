-- Prove2me | solution 1 for UpperTheory.GalS.carOfN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:43:08.410001+00:00
-- url     : https://prove2.me/submissions/3ad494ce-7827-484c-91b5-78391db3d80f

import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Theorems.hex_89.hex_33.Thm_UpperTheory_GalS_Aw_ofN
import Theorems.hex_6b.hex_ab.Thm_UpperTheory_GalS_IsGalU_ofN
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open UpperTheory.GalN (Ab)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
namespace UpperTheory.GalS
theorem _root_.solution (h : UpperTheory.GalN.CarU) : CarU := fun E Ω _ _ _ _ _ _ l _ ι a ha π hc hr => by
  obtain ⟨r, wt, HT, H, K⟩ := h E Ω l ι a ha π hc hr
  exact ⟨r, wt, HT, .ofN H, fun P AI T w hw A h O _ _ _ Bw hj σ hσ rc hrc _ => (K P AI T w hw A h O Bw hj).2 σ hσ rc hrc⟩
end UpperTheory.GalS
