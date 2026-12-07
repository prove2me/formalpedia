-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Sym.pCoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:52:08.604379+00:00
-- url     : https://prove2.me/submissions/30b96240-465f-4025-8852-464228612ddd

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_00.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_ImportsAlt
import Definitions.hex_4e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_Imports
import Definitions.hex_2e.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_ImportsBis
import Definitions.hex_89.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PCoc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_36.hex_a3.Thm_UpperTheory_V_Z_Kato_Sym_PC_coc
import Theorems.hex_21.hex_86.Thm_UpperTheory_V_Z_Kato_Sym_PC_eqv
import Theorems.hex_d2.hex_2e.Thm_UpperTheory_V_Z_Kato_Sym_PC_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.PCoc := by
  intro Ω _ _ _ ε X m c d M hm hc hd hc6 hd6 hL t w ht hw
  exact ⟨PC.eqv Ω ε X m c d M hm hc hd hc6 hd6 hL t w ht hw,
    PC.coc Ω ε X m c d M hm hc hd hc6 hd6 hL t w ht hw,
    PC.loc Ω ε X m c d M hm hc hd hc6 hd6 hL t w ht hw⟩
end UpperTheory.V.Z.Kato.Sym
