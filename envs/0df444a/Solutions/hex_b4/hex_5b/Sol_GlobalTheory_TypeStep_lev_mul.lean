-- Prove2me | solution 1 for GlobalTheory.TypeStep.lev_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:23:54.524434+00:00
-- url     : https://prove2.me/submissions/6fa0b3ce-fe7b-45e6-b7ea-6f21bc6fea13

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_92.hex_d7.Thm_GlobalTheory_TypeStep_bAA_mul
import Theorems.hex_af.hex_b1.Thm_GlobalTheory_TypeStep_bDA_mul
import Theorems.hex_ae.hex_10.Thm_GlobalTheory_TypeStep_bDD_mul
import Theorems.hex_43.hex_05.Thm_GlobalTheory_TypeStep_levA_val
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_TypeStep_levD_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {F : Type} [Field F] {r c : ℕ}
theorem solution {p q : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    ((levA (p * q), levD (p * q)) : GL (Fin r) F × GL (Fin c) F) = (levA p, levD p) * (levA q, levD q) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · simp only [Prod.fst_mul, Units.val_mul]
    rw [levA_val (bDA_mul hp hq), levA_val hp, levA_val hq, bAA_mul hp hq]
  · simp only [Prod.snd_mul, Units.val_mul]
    rw [levD_val (bDA_mul hp hq), levD_val hp, levD_val hq, bDD_mul hp hq]
