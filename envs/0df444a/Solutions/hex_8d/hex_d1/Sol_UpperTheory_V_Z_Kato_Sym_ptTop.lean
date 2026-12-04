-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.ptTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:58:33.114516+00:00
-- url     : https://prove2.me/submissions/4cb70f6d-09ab-4c47-966d-e475600e0f32

import Definitions.hex_1f.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_IsoEx
import Definitions.hex_a5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_TopUnit
import Definitions.hex_9e.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_ValComapLtOne
import Definitions.hex_6c.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_TopPtAlt
import Definitions.hex_21.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_TopPt
import Definitions.hex_92.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToK
import Definitions.hex_03.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PtTop
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_6f.hex_57.Thm_GlobalTheory_K4_TopEta_spec_of_units
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_K4_isTopEta_topEta
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_64.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_PT_isTopUnit
import Theorems.hex_59.hex_32.Thm_UpperTheory_V_Z_Kato_Sym_PT_isoEx
import Theorems.hex_71.hex_1e.Thm_UpperTheory_V_Z_Kato_Sym_PT_ptGal
import Theorems.hex_b3.hex_ec.Thm_UpperTheory_V_Z_Kato_Sym_PT_ptGam
import Theorems.hex_e3.hex_de.Thm_UpperTheory_V_Z_Kato_Sym_PT_ptIs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
attribute [local instance] algMdl
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.PtTop := by
  intro Ω _ _ _ ε X l n M hl hM hd u v hu hv huF hvF
  obtain ⟨e, he⟩ := isoEx Ω ε X M
  obtain ⟨h1, h2⟩ := TopEta.spec_of_units X hM.ne' hl.ne_zero hd (isTopUnit X M hu huF) (isTopUnit X M hv hvF)
  have hη := isTopEta_topEta X M h1
  refine ⟨_, ptIs Ω ε X l n M hl hM hd u v hu hv huF hvF e he _ hη, ptGam Ω ε X l n M hl hM hd u v hu hv huF hvF e he _ hη,
    fun s hs => ?_⟩
  have hw := h2 (topLift X M s)⁻¹
  have h0 : wGen X M l n u v s ≠ 0 := fun h => hw.1 (Subtype.ext h)
  exact ⟨Units.mk0 _ h0, rfl, ptGal Ω ε X l n M hl hM hd u v hu hv huF hvF e he _ hη s hs _ hw _ rfl⟩
end UpperTheory.V.Z.Kato.Sym
