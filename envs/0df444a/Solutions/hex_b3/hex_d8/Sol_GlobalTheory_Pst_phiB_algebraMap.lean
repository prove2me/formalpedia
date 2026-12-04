-- Prove2me | solution 1 for GlobalTheory.Pst.phiB_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:22.287262+00:00
-- url     : https://prove2.me/submissions/875636d6-1aed-431d-a9e6-dae062e8bb36

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_19.hex_0b.Thm_GlobalTheory_Pst_eq_of_pow_eq_one_of_norm_sub_lt
import Theorems.hex_03.hex_69.Thm_GlobalTheory_Pst_norm_eq_one_of_pow_eq_one
import Theorems.hex_38.hex_cf.Thm_GlobalTheory_Pst_kur_algHom_ext
import Theorems.hex_c9.hex_77.Thm_GlobalTheory_Pst_frobUr_root
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l)
namespace GlobalTheory.Pst
theorem _root_.solution (c : ↥(MaximalUnramifiedExtension l)) :
    P.φB (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B (frobUr l c) := by
  have : P.φB.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(MaximalUnramifiedExtension l) P.R.B) =
      (IsScalarTower.toAlgHom ℚ_[l] ↥(MaximalUnramifiedExtension l) P.R.B).comp (frobUr l) := by
    refine kur_algHom_ext fun c m h0 hm hc => ?_
    have hc' : (c : Om l) ^ m = 1 := congrArg Subtype.val hc
    let x : ↥(K0 (adjExt (c : Om l))) := ⟨c, mem_adjExt _, c.2⟩
    have hx : x ^ m = 1 := Subtype.ext hc'
    have h1 := (P.PD (adjExt (c : Om l))).φ_K₀ x
    rw [P.PD_φ] at h1
    have h2 : (((P.PD (adjExt (c : Om l))).σ x : ↥(K0 (adjExt (c : Om l)))) : Om l) = (c : Om l) ^ l := by
      refine eq_of_pow_eq_one_of_norm_sub_lt hm ?_ (by rw [← pow_mul, mul_comm, pow_mul, hc', one_pow])
        (P.PD_σ _ x (norm_eq_one_of_pow_eq_one h0 hc').le)
      have : (P.PD (adjExt (c : Om l))).σ x ^ m = 1 := by rw [← map_pow, hx, map_one]
      exact congrArg Subtype.val this
    rw [AlgHom.comp_apply, AlgHom.comp_apply, frobUr_root c m h0 hm hc]
    refine h1.trans ?_
    exact congrArg (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) (Subtype.ext h2)
  exact AlgHom.congr_fun this c
end GlobalTheory.Pst
