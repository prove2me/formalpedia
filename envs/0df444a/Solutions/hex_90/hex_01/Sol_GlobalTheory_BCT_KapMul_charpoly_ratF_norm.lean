-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.charpoly_ratF_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:33.458078+00:00
-- url     : https://prove2.me/submissions/98dbb21a-1cc4-4434-abc6-bdeead30521d

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_88.hex_49.Thm_GlobalTheory_BCT_KapMul_ratF_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution {n : ℕ} (δ : GL (Fin n) E) :
    (ratF E n δ * thF E n (ratF E n δ)).val.charpoly = (δ * thE E n δ).val.charpoly.map (algebraMap E (Af E)) := by
  rw [ratF_norm, ← Matrix.charpoly_map]; rfl
end GlobalTheory.BCT.KapMul
