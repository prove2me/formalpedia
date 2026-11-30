-- Prove2me | solution 1 for GlobalTheory.LTLog.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:09:20.424722+00:00
-- url     : https://prove2.me/submissions/9f9ee3f1-b2b5-451e-b1ef-99b590ee612c

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LTLog_constantCoeff_log
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_LTLog_coeff_one_log
import Theorems.hex_70.hex_58.Thm_GlobalTheory_LTLog_log_subst_self
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_LTLog_log_subst_lubinTateHom
import Theorems.hex_2a.hex_70.Thm_GlobalTheory_LTLog_log_subst_formalGroup
import Theorems.hex_26.hex_55.Thm_GlobalTheory_LTLog_pow_log_mul_coeff_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution :
    PowerSeries.constantCoeff (log K hπ hf) = 0 ∧ PowerSeries.coeff 1 (log K hπ hf) = 1 ∧
    PowerSeries.subst (map (algebraMap A K) (lubinTateFormalGroup hπ hf).toPowerSeries)
        (log K hπ hf) =
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) K) (log K hπ hf) +
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) K) (log K hπ hf) ∧
    (∀ a : A, PowerSeries.subst
        (PowerSeries.map (algebraMap A K) (lubinTateHom hπ hf hf a).toPowerSeries) (log K hπ hf) =
      PowerSeries.C (algebraMap A K a) * log K hπ hf) ∧
    PowerSeries.subst (PowerSeries.map (algebraMap A K) f) (log K hπ hf) =
      PowerSeries.C (algebraMap A K π) * log K hπ hf ∧
    ∀ k : ℕ, ∃ b : A, algebraMap A K π ^ Nat.log (Nat.card (IsLocalRing.ResidueField A)) k *
      PowerSeries.coeff k (log K hπ hf) = algebraMap A K b :=
  ⟨constantCoeff_log K hπ hf, coeff_one_log K hπ hf, log_subst_formalGroup K hπ hf,
    log_subst_lubinTateHom K hπ hf hf, log_subst_self K hπ hf, pow_log_mul_coeff_mem K hπ hf⟩
end GlobalTheory.LTLog
