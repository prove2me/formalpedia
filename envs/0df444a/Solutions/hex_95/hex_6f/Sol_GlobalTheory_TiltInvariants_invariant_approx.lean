-- Prove2me | solution 1 for GlobalTheory.TiltInvariants.invariant_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:33.224414+00:00
-- url     : https://prove2.me/submissions/bbde5c36-6bb2-48f6-8d36-25eb217c8111

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_87.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMemCyclotomicLayerPrimeRpow
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_6e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTateMaximalIdealKillsFirstCohomologyStatement
import Definitions.hex_e2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerFixedIffMemCompletedIntegersStatement
import Definitions.hex_78.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfNormSubLtOne
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Theorems.hex_be.hex_2c.Thm_GlobalTheory_TiltInvariants_exists_between
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_TiltInvariants_exists_near_Ohat
import Theorems.hex_b7.hex_56.Thm_GlobalTheory_TiltInvariants_mem_lifts
import Theorems.hex_ec.hex_10.Thm_GlobalTheory_TiltInvariants_mk_eq_iff
import Theorems.hex_1a.hex_85.Thm_GlobalTheory_TiltInvariants_Ohat_mem
import Theorems.hex_ca.hex_14.Thm_GlobalTheory_TiltInvariants_eps_ne_one
import Theorems.hex_07.hex_81.Thm_GlobalTheory_RingBasics_mem_OC
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_21.hex_64.Thm_GlobalTheory_TiltAlgClosed_dvd_of_untilt_dvd
import Theorems.hex_f6.hex_e3.Thm_GlobalTheory_TiltAlgClosed_mk_sharpRoot
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_TiltAlgClosed_sharpRoot_pow
import Theorems.hex_12.hex_3b.Thm_IntegralComplexMem_Bridge_RingBasics_mem_OC
import Theorems.hex_d6.hex_e5.Thm_PrimeNeZero_Bridge_RingBasics_p_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TiltInvariants
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
open scoped Formalism.Per
open GlobalTheory.TiltAlgClosed
namespace GlobalTheory.TiltInvariants
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (x : OCb l), (∀ h ∈ Hinf K, AI.actT h x = x) → ∀ n : ℕ, ∃ y ∈ Subring.closure (Set.range AI.εroot ∪ {xb | ∃ c : Om l, c ∈ K0 K ∧ ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ c ^ m = 1 ∧ IsTiltOf c m xb}), (AI.ε - 1) ^ n ∣ x - y := by
  intro l _ P AI K x hx n
  have hp : l.Prime := Fact.out
  obtain ⟨a, ha, hla, ha1⟩ := exists_between K
  have hlpos : 0 < ‖(l : PadicComplex l)‖ := norm_pos_iff.2 GlobalTheory.RingBasics.p_ne_zero
  have hapos : 0 < ‖a‖ := hlpos.trans hla
  set δ := ‖(l : PadicComplex l)‖ / ‖a‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one hapos).2 hla
  have hlδ : ‖(l : PadicComplex l)‖ ≤ δ := by
    rw [hδ, le_div_iff₀ hapos]
    exact mul_le_of_le_one_right hlpos.le ha1.le
  set e : OCb l := (AI.ε - 1) ^ n with he
  have he0 : (e.untilt : PadicComplex l) ≠ 0 := by
    intro h
    have h0 : e.untilt = 0 := Subtype.ext h
    have : (0 : OCb l) ∣ e := dvd_of_untilt_dvd (by rw [h0]; exact dvd_zero _)
    exact pow_ne_zero n (eps_ne_one AI) (zero_dvd_iff.1 this)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 he0) hδ1
  have hN' : δ ^ l ^ N ≤ ‖(e.untilt : PadicComplex l)‖ :=
    (pow_le_pow_of_le_one hδ0 hδ1.le (Nat.lt_pow_self hp.one_lt).le).trans hN.le
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {((l : ℕ) : OC l)})
    (PreTilt.coeff N x)
  obtain ⟨y', hy', hyy'⟩ := exists_near_Ohat AI.actC ⟨AI.actC_ext, AI.actC_norm⟩ K a ha hla ha1
    (y : PadicComplex l) ((GlobalTheory.RingBasics.mem_OC _).1 y.2) (fun h hh => by
      obtain ⟨y₁, h1, h2⟩ := AI.actT_coeff h x N y hy.symm
      rw [hx h hh, ← hy, eq_comm, mk_eq_iff, h1] at h2
      exact h2)
  obtain ⟨y₂, ⟨w, hw, hwy⟩, rfl⟩ := mem_lifts.1 (Ohat_mem AI K N y' hy')
  refine ⟨w, hw, dvd_of_untilt_dvd ?_⟩
  have h1 := mk_sharpRoot (x - w) N
  rw [map_sub, ← hy, hwy, ← map_sub, mk_eq_iff] at h1
  have h2 : ‖((sharpRoot (x - w) N : OC l) : PadicComplex l)‖ ≤ δ := by
    have : ((sharpRoot (x - w) N : OC l) : PadicComplex l) =
        (((sharpRoot (x - w) N : OC l) : PadicComplex l) - ((y - y₂ : OC l) : PadicComplex l)) +
          ((y : PadicComplex l) - y₂) := by
      push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hlδ) hyy')
  have h3 : ‖((x - w).untilt : PadicComplex l)‖ ≤ ‖(e.untilt : PadicComplex l)‖ := by
    rw [← sharpRoot_pow (x - w) N, SubmonoidClass.coe_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans hN'
  refine ⟨⟨((x - w).untilt : PadicComplex l) / e.untilt, (GlobalTheory.RingBasics.mem_OC _).2 ?_⟩, Subtype.ext ?_⟩
  · rwa [norm_div, div_le_one (norm_pos_iff.2 he0)]
  · push_cast
    field_simp
end GlobalTheory.TiltInvariants
