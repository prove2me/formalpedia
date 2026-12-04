-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lowS_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:24:44.11026+00:00
-- url     : https://prove2.me/submissions/f11646d4-f8b8-42ac-8bd6-164bbacfac73

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_94.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenA
import Definitions.hex_31.hex_8b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsCellFunctional
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_b1.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_FixedNeBotOfEquiv
import Theorems.hex_48.hex_7b.Thm_DiscreteGroups_sglob_DzType_toZMod_eq_zero_iff
import Theorems.hex_fd.hex_42.Thm_DiscreteGroups_sglob_DzType_lowS_apply
import Theorems.hex_a8.hex_58.Thm_DiscreteGroups_sglob_DzIso_valuation_lt_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (m : ℕ) : ∀ y ∈ lowS i m, ∀ a b, a < b →
    valuation (w.adicCompletion E) (((y : GL (Fin m) (w.adicCompletion E)) : Matrix (Fin m) (Fin m) _) a b) < 1 := by
  rintro _ ⟨x, hx, rfl⟩ a b hab
  rw [lowS_apply, DiscreteGroups.sglob.DzIso.valuation_lt_iff i hi, ← toZMod_eq_zero_iff]
  exact hx a b hab
end DiscreteGroups.sglob.DzType
