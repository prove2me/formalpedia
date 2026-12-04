-- Prove2me | solution 1 for GlobalTheory.EtaProduct.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:20:37.71659+00:00
-- url     : https://prove2.me/submissions/02d69d8f-d302-4225-8106-f7daeefb7b05

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_22.hex_c7.Thm_GlobalTheory_EtaProduct_mult_smul
import Theorems.hex_cb.hex_a3.Thm_GlobalTheory_EtaProduct_val_int
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
namespace GlobalTheory.EtaProduct
theorem _root_.solution {E : Type} [Field E] [NumberField E] (s : E ≃ₐ[ℚ] E) (Q : HeightOneSpectrum (𝓞 E))
    (hQ : s • Q.asIdeal = Q.asIdeal) {r : 𝓞 E} (hr : r ≠ 0) : Q.valuation E (s (r : E)) = Q.valuation E (r : E) := by
  have h : Ideal.span {s • r} = s • Ideal.span {r} := by
    rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
    rfl
  have h0 : s • r ≠ 0 := fun h => hr (MulAction.injective s (h.trans (smul_zero s).symm))
  have := val_int Q h0
  rw [h, mult_smul s Q hQ, ← val_int Q hr] at this
  exact this
end GlobalTheory.EtaProduct
