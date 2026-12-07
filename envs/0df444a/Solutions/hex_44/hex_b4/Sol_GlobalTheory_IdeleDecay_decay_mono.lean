-- Prove2me | solution 1 for GlobalTheory.IdeleDecay.decay_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:19.334478+00:00
-- url     : https://prove2.me/submissions/3e689d5a-2f6a-4173-ae24-423909294293

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_IdeleDecay_size_nonneg
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleDecay
open scoped Classical
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
namespace GlobalTheory.IdeleDecay
theorem _root_.solution {N m m' : ℕ} (h : m ∣ m') (l : (AE F E)ˣ) : decay F E N m l ≤ decay F E N m' l := by
  obtain ⟨c, rfl⟩ := h
  unfold decay
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    intro i v
    have := h1 i v
    rw [Nat.cast_mul, mul_comm (m : AF F) (c : AF F), mul_assoc, map_mul]
    refine mul_mem ?_ this
    rw [map_natCast]
    exact natCast_mem (v.adicCompletionIntegers F) c
  · exact inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (size_nonneg _)) _)
  · exact le_rfl
end GlobalTheory.IdeleDecay
