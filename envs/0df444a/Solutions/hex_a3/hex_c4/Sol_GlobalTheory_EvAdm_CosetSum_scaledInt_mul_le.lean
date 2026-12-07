-- Prove2me | solution 1 for GlobalTheory.EvAdm.CosetSum.scaledInt_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:54.361291+00:00
-- url     : https://prove2.me/submissions/ee4ea2b9-6cbf-4ed0-a17d-1cba00505b37

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledIndicatorCosetSum
import Theorems.hex_ee.hex_86.Thm_GlobalTheory_EvAdm_CosetSum_int_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_3c.Thm_GlobalTheory_EvAdm_mem_scaledInt
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.EvAdm GlobalTheory.EvAdm.CosetSum
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type}
namespace GlobalTheory.EvAdm.CosetSum
theorem _root_.solution {a : F} (ha : a ≠ 0) {m : 𝓞 F} (hm : m ≠ 0) :
    scaledInt F κ (a * m) ≤ scaledInt F κ a := by
  intro z hz
  rw [mem_scaledInt] at hz ⊢
  intro i v
  have hm' : algebraMap F (v.adicCompletion F) (m : F) ≠ 0 :=
    (map_ne_zero _).2 (by exact_mod_cast hm)
  have e : (algebraMap F (v.adicCompletion F) a)⁻¹ * (z i) v =
      algebraMap F (v.adicCompletion F) (m : F) *
        ((algebraMap F (v.adicCompletion F) (a * m))⁻¹ * (z i) v) := by
    set A := algebraMap F (v.adicCompletion F) a
    set M := algebraMap F (v.adicCompletion F) (m : F)
    rw [map_mul, mul_inv, ← mul_assoc, ← mul_assoc, mul_comm M A⁻¹, mul_assoc A⁻¹ M M⁻¹,
      mul_inv_cancel₀ hm', mul_one]
  rw [e]
  exact mul_mem (int_mem v m) (hz i v)
end GlobalTheory.EvAdm.CosetSum
