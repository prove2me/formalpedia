-- Prove2me | solution 1 for GlobalTheory.Ord2.DivChain.cg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T14:29:22.329483+00:00
-- url     : https://prove2.me/submissions/83cd3f09-3805-487e-bba4-ec175d7565b7

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_70.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisibleOrdinarySelmerChainExistsIntegralRepres
import Theorems.hex_e5.hex_16.Thm_GlobalTheory_Ord2_DivChain_norm_l_le_one
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_25.hex_43.Thm_GlobalTheory_Ord2_CupCob_norm_le_one_of_mem
import Theorems.hex_e3.hex_a3.Thm_PI_LocalEndW_norm_le_one_of_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.DivChain
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.DivChain
theorem _root_.solution (c : Coef l) {n E : ℕ} (h : n ≤ E) {a b w : Qbar l} (hw : w ∈ c.O)
    (e : a - b = (l : Qbar l) ^ E * w) : Cg n a b := by
  unfold Cg
  rw [e, norm_mul, norm_pow, norm_pow]
  calc ‖(l : Qbar l)‖ ^ E * ‖w‖ ≤ ‖(l : Qbar l)‖ ^ E * 1 :=
        mul_le_mul_of_nonneg_left (CupCob.norm_le_one_of_mem c hw) (by positivity)
    _ = ‖(l : Qbar l)‖ ^ E := mul_one _
    _ ≤ ‖(l : Qbar l)‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) (norm_l_le_one c) h
end GlobalTheory.Ord2.DivChain
