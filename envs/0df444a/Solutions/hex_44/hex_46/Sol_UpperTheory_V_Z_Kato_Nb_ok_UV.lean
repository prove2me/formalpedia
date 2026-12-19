-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Nb.ok_UV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T19:00:36.344639+00:00
-- url     : https://prove2.me/submissions/74db0136-4dff-4218-a5f2-75a716957435

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
import Theorems.hex_d6.hex_b2.Thm_UpperTheory_V_Z_Kato_Nb_aU_mod
import Theorems.hex_0a.hex_7f.Thm_UpperTheory_V_Z_Kato_Nb_aV_mod
import Theorems.hex_85.hex_70.Thm_UpperTheory_V_Z_Kato_Nb_ok_of_mod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb
namespace UpperTheory.V.Z.Kato.Nb
theorem _root_.solution {M l L N : ℕ} (hl : l.Prime) (h2 : l ≠ 2) (hc : Nat.Coprime l N) (hL : 1 ≤ L) (h : l ∣ M) (x : ZMod N) :
    Ok (rz M (aU l L N x)) (rz M (aV l L N)) :=
  ok_of_mod hl h2 hc h (aU_mod hL x).1 (aV_mod hL).2
end UpperTheory.V.Z.Kato.Nb
