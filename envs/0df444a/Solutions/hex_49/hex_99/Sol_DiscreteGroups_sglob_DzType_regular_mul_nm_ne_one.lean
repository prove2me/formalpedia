-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.regular_mul_nm_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:25:32.103622+00:00
-- url     : https://prove2.me/submissions/76180b02-02d1-42f2-bcda-12224933750a

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_GalUnitCompat
import Definitions.hex_a1.hex_1e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEig
import Definitions.hex_fa.hex_4d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalInd
import Definitions.hex_f3.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_LpTwistLpTwist
import Definitions.hex_b0.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalChi
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_35.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalOne
import Theorems.hex_0c.hex_6a.Thm_DiscreteGroups_sglob_DzType_nmChar_pow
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {g n : ℕ} [Fact g.Prime] (hn : 2 ≤ n) {K : Type} [Field K] [Algebra (ZMod g) K]
    {ξ : Kˣ →* ℂˣ} (hξ : GlobalTheory.Published.IsRegularChar g n ξ) (χ₀ : (ZMod g)ˣ →* ℂˣ) : ξ * nmChar K χ₀ ≠ 1 := by
  intro h1
  have hξe : ξ = (nmChar K χ₀)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have := hξ 0 1 (by omega) (by omega) (by rw [hξe, pow_zero, pow_one, pow_one, inv_pow, nmChar_pow])
  omega
end DiscreteGroups.sglob.DzType
