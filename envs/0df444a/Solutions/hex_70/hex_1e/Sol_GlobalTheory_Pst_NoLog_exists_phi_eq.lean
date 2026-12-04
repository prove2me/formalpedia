-- Prove2me | solution 1 for GlobalTheory.Pst.NoLog.exists_phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:48.08949+00:00
-- url     : https://prove2.me/submissions/8ed55825-711c-4a06-bbe2-331c2f1569d3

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
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_99.hex_52.Thm_GlobalTheory_Pst_localPrime_frobenius_periodT
import Theorems.hex_33.hex_6b.Thm_GlobalTheory_Pst_phiB_actQ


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
namespace GlobalTheory.Pst.NoLog
theorem _root_.solution (P : LocPrime l) (b : P.R.B) (c : GQ l → ℚ_[l])
    (h : ∀ g : GQ l, P.actQ g b - b = c g • P.tB) :
    ∃ b' : P.R.B, P.φB b' = (l : ℚ_[l]) • b' ∧ ∀ g : GQ l, P.actQ g b' - b' = c g • P.tB := by
  obtain ⟨k, hk⟩ := (P.PD (botExt l)).invB (P.φB b - (l : ℚ_[l]) • b) fun g => by
    rw [P.PD_actB, map_sub, map_smul, ← phiB_actQ, sub_eq_iff_eq_add.1 (h g), map_add, map_smul, localPrime_frobenius_periodT,
      smul_add, smul_comm]
    abel
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 k.2.1
  have hka : k = algebraMap ℚ_[l] _ a := Subtype.ext ha.symm
  rw [hka, ← IsScalarTower.algebraMap_apply] at hk
  have hl : (l : ℚ_[l]) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Fact.out : l.Prime).ne_one)
  refine ⟨b + algebraMap ℚ_[l] _ (a / ((l : ℚ_[l]) - 1)), ?_, fun g => ?_⟩
  · rw [map_add, AlgHom.commutes, smul_add, eq_sub_iff_add_eq.1 hk |>.symm, Algebra.smul_def (l : ℚ_[l]) (algebraMap _ _ _),
      ← map_mul, add_comm (algebraMap _ _ a), add_assoc, ← map_add]
    congr 2
    field_simp
    ring
  · rw [map_add, AlgEquiv.commutes, ← h g]; abel
end GlobalTheory.Pst.NoLog
