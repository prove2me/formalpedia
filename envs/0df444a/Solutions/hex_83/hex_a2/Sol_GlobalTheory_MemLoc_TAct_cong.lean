-- Prove2me | solution 1 for GlobalTheory.MemLoc.TAct.cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:40.421925+00:00
-- url     : https://prove2.me/submissions/32d251dd-faec-4226-9fe5-76fe6902250f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_37.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddMulDerivativeTrunc
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLogTeichmullerAcrisEqMuMulUnitStatement
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Theorems.hex_dd.hex_64.Thm_GlobalTheory_MemLoc_TAct_logA_mul
import Theorems.hex_9c.hex_7c.Thm_GlobalTheory_MemLoc_TAct_logA_pow
import Theorems.hex_39.hex_b2.Thm_GlobalTheory_MemLoc_TAct_iter_pow
import Theorems.hex_3d.hex_30.Thm_GlobalTheory_MemLoc_TAct_eps_untilt
import Theorems.hex_ee.hex_16.Thm_GlobalTheory_MemLoc_TAct_zeta_pow
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_07.hex_58.Thm_GlobalTheory_T_acris_logTeichmuller_unique_galois_frobenius_bdR
import Theorems.hex_59.hex_47.Thm_GlobalTheory_T_exists_log_teichmuller_acris_eq_mu_mul_unit
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
import Theorems.hex_4d.hex_d9.Thm_P2M_GlobalTheory_RingBasics_untilt__F_197214acba2d
import Theorems.hex_34.hex_66.Thm_P2M_UntiltFrobenius_Bridge_RingBasics_untilt__F_07f434e6601c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TAct
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TAct
theorem _root_.solution (C : Core l) (g : GQ l) (m : ℕ) : ∃ w : Per.Acris l,
    sigA g C.t - ((PadicInt.toZModPow m (C.χ g : ℤ_[l])).val : Per.Acris l) * C.t = (l : Per.Acris l) ^ m * w := by
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  set a := (PadicInt.toZModPow m (C.χ g : ℤ_[l])).val with ha
  obtain ⟨b, hb⟩ : ∃ b, a + b = l ^ m := Nat.exists_eq_add_of_le (ZMod.val_lt _).le |>.imp fun _ h => h.symm
  set em := ((frobeniusEquiv (Per.Fl l) l).symm)^[m] C.ε with hem
  have hε := eps_untilt C
  have hr : ((em.untilt : Per.OC l) : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (C.ζ m) := C.ε_root m
  have he : (Per.σF g em * em ^ b).untilt = 1 := by
    rw [map_mul, map_pow, GlobalTheory.RingBasics.untilt_σF]
    apply Subtype.ext
    have h1 : ((Per.σO g em.untilt : Per.OC l) : ℂ_[l]) = Per.σC g (em.untilt : ℂ_[l]) :=
      GlobalTheory.RingIface.sigO_coe l g _
    have h2 : Per.σC g (algebraMap (Om l) ℂ_[l] (C.ζ m)) = algebraMap (Om l) ℂ_[l] (g (C.ζ m)) :=
      GlobalTheory.RingBasics.σC_coe g _
    push_cast
    rw [h1, hr, h2, C.χ_cyc g m _ (zeta_pow C m), ← ha, ← map_pow, ← map_mul, ← pow_add, hb, zeta_pow, map_one]
  obtain ⟨z, _, hz, -, -⟩ := GlobalTheory.T.exists_log_teichmuller_acris_eq_mu_mul_unit l _ he
  have h1 := logA_pow C.j_cris he hz (l ^ m)
  have hgε : (Per.σF g C.ε).untilt = 1 := by rw [GlobalTheory.RingBasics.untilt_σF, hε, map_one]
  have h2 := logA_mul C.j_cris hgε (by rw [map_pow, hε, one_pow])
    ((GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l _ _ hε C.t_log).2.1 g) (logA_pow C.j_cris hε C.t_log b)
  have h3 : (Per.σF g em * em ^ b) ^ (l ^ m) = Per.σF g C.ε * C.ε ^ b := by
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm b, pow_mul, hem, iter_pow]
  rw [h3] at h1
  have h4 := (GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l _ _ (by rw [map_mul, hgε, map_pow, hε, one_pow, one_mul]) h1).1 _ h2
  refine ⟨z - C.t, ?_⟩
  have h5 : (a : Per.Acris l) + b = (l : Per.Acris l) ^ m := by exact_mod_cast congrArg (Nat.cast : ℕ → Per.Acris l) hb
  push_cast at h4
  linear_combination h4 - C.t * h5
end GlobalTheory.MemLoc.TAct
