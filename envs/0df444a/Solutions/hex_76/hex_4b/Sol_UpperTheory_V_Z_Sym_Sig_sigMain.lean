-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.sigMain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:38:07.107622+00:00
-- url     : https://prove2.me/submissions/8e3f8fc9-7309-4d80-8a6d-5473a8bde152

import Definitions.hex_9e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_NotIntegral
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_TauOfRoots
import Definitions.hex_7b.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkGOrb
import Definitions.hex_61.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkS
import Definitions.hex_6c.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkKValLt
import Definitions.hex_25.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_OkDOrb
import Definitions.hex_b1.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_SigMain
import Theorems.hex_e0.hex_aa.Thm_UpperTheory_V_Z_Sym_Sig_okDOrb
import Theorems.hex_db.hex_e8.Thm_UpperTheory_V_Z_Sym_Sig_okG
import Theorems.hex_16.hex_1d.Thm_UpperTheory_V_Z_Sym_Sig_okGOrb
import Theorems.hex_ed.hex_30.Thm_UpperTheory_V_Z_Sym_Sig_okK
import Theorems.hex_68.hex_2f.Thm_UpperTheory_V_Z_Sym_Sig_okLev
import Theorems.hex_f3.hex_c5.Thm_UpperTheory_V_Z_Sym_Sig_okS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open UpperTheory.V.Z.Sym.Sig
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution : UpperTheory.V.Z.Sym.Sig.SigMain := by
  intro k _ _ _ _ O _ _ hO h2 Δ s hs hs0 V Ry hR χ hχ
  obtain ⟨hJ, hJf, hJ2, hJ2f, hcG, hcS, hreg⟩ := okLev k O hO h2 Δ s hs hs0 V Ry hR χ hχ
  exact ⟨hcG, hcS, hcS, hJ, hJf, hJ2, hJ2f, hreg,
    fun t ht => (okG k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).1,
    fun t ht => (okG k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).2.1,
    fun t ht => (okG k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).2.2,
    fun t ht => okGOrb k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht,
    fun t ht => (okS k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).1,
    fun t ht => (okS k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).2.1,
    fun t ht => (okS k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).2.2,
    fun t ht => (okK k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).1,
    fun t ht => (okK k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).2.1,
    fun t ht => (okK k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht).2.2,
    fun t ht => okDOrb k O hO h2 Δ s hs hs0 V Ry hR χ hχ t ht⟩
end UpperTheory.V.Z.Sym.Sig
