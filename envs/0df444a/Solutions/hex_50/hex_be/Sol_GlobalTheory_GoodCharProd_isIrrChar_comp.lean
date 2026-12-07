-- Prove2me | solution 1 for GlobalTheory.GoodCharProd.isIrrChar_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:13:29.343484+00:00
-- url     : https://prove2.me/submissions/a041186e-ecf8-4c33-bfd8-e0ef170d3edf

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_17.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_CharacterEqOfRepIso
import Definitions.hex_b4.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_ConjugateCharacterFormula
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_a9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffChiIdemMul
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_0a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProducStatement
import Definitions.hex_97.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCharacterPlacewiseCuspidalParabolicProduct
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open GlobalTheory GlobalTheory.GoodCharProd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GoodCharProd
theorem _root_.solution {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] (e : G' ≃* G) {χ : G → ℂ}
    (h : Formalism.L2.NT.IsIrrChar χ) : Formalism.L2.NT.IsIrrChar fun x => χ (e x) := by
  obtain ⟨⟨n, ρ, hρ⟩, hip⟩ := h
  refine ⟨⟨n, ρ.comp e.toMonoidHom, fun x => hρ _⟩, ?_⟩
  unfold Formalism.L2.NT.ipG at hip ⊢
  rw [Fintype.card_congr e.toEquiv, ← hip]
  exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl
end GlobalTheory.GoodCharProd
