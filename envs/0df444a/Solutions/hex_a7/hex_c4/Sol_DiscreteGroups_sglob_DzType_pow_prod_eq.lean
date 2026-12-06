-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.pow_prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:07.372422+00:00
-- url     : https://prove2.me/submissions/4e2cd255-8767-4363-9ad2-67ecff554c02

import Mathlib
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
import Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {ι : Type*} [Fintype ι] (R : ι → ℕ) (F1 F2 : ι → ℂ) (hF : ∀ j, F1 j ^ R j = F2 j ^ R j) :
    (∏ j, F1 j) ^ (∏ j, R j) = (∏ j, F2 j) ^ (∏ j, R j) := by
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem R (Finset.mem_univ j)
  rw [hd, pow_mul, pow_mul, hF]
end DiscreteGroups.sglob.DzType
