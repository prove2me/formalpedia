-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.int_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:02.641363+00:00
-- url     : https://prove2.me/submissions/c673f28c-78d1-45e3-aeab-2f57ed9b3ad6

import Mathlib
import Definitions.hex_83.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_HRSmulERight
import Definitions.hex_70.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OneMemOev
import Theorems.hex_15.hex_8b.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_one_mem_oev
import Theorems.hex_1e.hex_f1.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_trV_mem
import Theorems.hex_2c.hex_90.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_trV_alg
import Theorems.hex_84.hex_f1.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_pow_unbdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_a6.hex_a8.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_oev_mul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution (c : Fv F v) (hc : algebraMap (Fv F v) (Fv F v ⊗[F] E) c ∈ OEv (E := E) v) :
    c ∈ v.adicCompletionIntegers F := by
  by_contra hn
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, not_le] at hn
  have hpow : ∀ k : ℕ, algebraMap (Fv F v) (Fv F v ⊗[F] E) (c ^ k) ∈ OEv (E := E) v := by
    intro k
    induction k with
    | zero => rw [pow_zero, map_one]; exact one_mem_oev v
    | succ k ih => rw [pow_succ, map_mul]; exact oev_mul v ih hc
  have hd0 : algebraMap F (Fv F v) (Module.finrank F E : F) ≠ 0 :=
    (map_ne_zero _).2 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  obtain ⟨k, hk⟩ := pow_unbdd hn ((Valuation.ne_zero_iff _).2 hd0)
  have := trV_mem v (hpow k)
  rw [trV_alg, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_pow] at this
  exact absurd this (not_le.2 hk)
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
