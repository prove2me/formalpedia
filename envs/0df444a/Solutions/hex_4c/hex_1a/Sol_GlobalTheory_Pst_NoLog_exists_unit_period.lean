-- Prove2me | solution 1 for GlobalTheory.Pst.NoLog.exists_unit_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:23:11.655623+00:00
-- url     : https://prove2.me/submissions/d5d60dde-8549-4a1a-a829-31a33f4b41b7

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_cc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenAdd
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegral
import Definitions.hex_85.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumFactorial
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_Pst_NoLog_exists_exponent
import Theorems.hex_6d.hex_cf.Thm_GlobalTheory_Pst_NoLog_exists_period_acris
import Theorems.hex_3c.hex_61.Thm_CrisGeneratorAlgebra_Bridge_zB_alg
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_60.hex_a0.Thm_GlobalTheory_MemLoc_zeta_pow_iter
import Theorems.hex_b8.hex_03.Thm_GlobalTheory_RingIface_zB_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.NoLog
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.Pst.NoLog
theorem _root_.solution {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) :
    ∃ (μ : ℕ → Om l) (d : GQ l → ℤ_[l]) (y : P.R.B), (∀ m : ℕ, μ m ^ (l ^ m) = ((l + 1 : ℕ) : Om l)) ∧
      (∀ (g : GQ l) (m : ℕ), g (μ m) = P.ζQ m ^ (PadicInt.toZModPow m (d g)).val * μ m) ∧
      ∀ g : GQ l, P.actQ g y - y = (d g : ℚ_[l]) • P.tB := by
  obtain ⟨C, hC⟩ := FitsEx.exists_fits l P AI T
  choose r hr using fun x : Om l => IsAlgClosed.exists_pow_nat_eq x (Fact.out : l.Prime).pos
  have hs : ∀ m, r^[m + 1] ((l + 1 : ℕ) : Om l) ^ l = r^[m] ((l + 1 : ℕ) : Om l) := fun m => by
    rw [Function.iterate_succ_apply', hr]
  choose d hd using exists_exponent P (fun m => r^[m] ((l + 1 : ℕ) : Om l)) hs _ (Nat.succ_ne_zero l) rfl
  obtain ⟨Y, hY⟩ := exists_period_acris C (fun m => r^[m] ((l + 1 : ℕ) : Om l)) hs rfl
  refine ⟨_, d, T.eB.symm (algebraMap (Per.Acris l) (Per.Bcris l) Y), fun m => ?_, hd, fun g => ?_⟩
  · have := zeta_pow_iter (ζ := fun m => r^[m] ((l + 1 : ℕ) : Om l)) hs 0 m
    rwa [zero_add] at this
  · apply T.eB.injective
    rw [map_sub, T.actB, RingEquiv.apply_symm_apply, (ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.1,
      hY g (d g) (by rw [hC.ζ]; exact hd g), Algebra.smul_def, map_mul, T.zB, hC.t, map_add, map_mul,
      add_sub_cancel_left, GlobalTheory.RingIface.zB_alg]
    rfl
end GlobalTheory.Pst.NoLog
