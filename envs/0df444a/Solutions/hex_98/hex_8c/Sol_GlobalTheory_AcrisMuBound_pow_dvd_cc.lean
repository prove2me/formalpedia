-- Prove2me | solution 1 for GlobalTheory.AcrisMuBound.pow_dvd_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:14.206737+00:00
-- url     : https://prove2.me/submissions/7052827c-b5ce-4227-afcb-2e61dc933d81

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationBoundOfPrimePowDvdMuPowAcris
import Theorems.hex_7e.hex_a3.Thm_GlobalTheory_AcrisMuBound_cc_natCast_l
import Theorems.hex_16.hex_ef.Thm_GlobalTheory_AcrisMuBound_cc_teich
import Theorems.hex_52.hex_9e.Thm_GlobalTheory_AcrisMuBound_l_ne_zero_ainf
import Theorems.hex_53.hex_04.Thm_GlobalTheory_AcrisMuBound_mem_of_l_pow_mul
import Theorems.hex_22.hex_19.Thm_GlobalTheory_AcrisMuBound_acris0_le
import Theorems.hex_ac.hex_06.Thm_GlobalTheory_AcrisMuBound_exists_of_dvd
import Theorems.hex_3b.hex_f8.Thm_GlobalTheory_AcrisMuBound_ne_zero_of_untilt
import Theorems.hex_61.hex_c7.Thm_CrisZeroLeAlt_Bridge_acris0_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_e0.hex_a8.Thm_GlobalTheory_MemLoc_PhiInj_acris0_le
import Theorems.hex_54.hex_7b.Thm_GlobalTheory_RingIface_acris0_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AcrisMuBound
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.AcrisMuBound
theorem _root_.solution (hl2 : 2 ≤ l) {ϖ : OCb l} (hϖ : ϖ.untilt = (l : Per.OC l)) {n : ℕ} {y : Ainf l}
    (h : (l : Per.Acris l) ^ n ∣ ainfToAcris l y) : ϖ ^ ((l - 1) * n) ∣ WittVector.constantCoeff y := by
  obtain ⟨z, hz0, hz⟩ := exists_of_dvd h
  obtain ⟨m, a, ha, hza⟩ := acris0_le hl2 hϖ hz0
  have hinj : Function.Injective (algebraMap (Per.Ainf l) (Per.AinfP l)) :=
    IsLocalization.injective (Per.AinfP l) (powers_le_nonZeroDivisors_of_noZeroDivisors l_ne_zero_ainf)
  have h1 : (l : Ainf l) ^ m * y = (l : Ainf l) ^ n * a := by
    apply hinj
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, ← hz, ← hza]
    ring
  have h2 : y ∈ Iw ϖ ^ n := by
    refine mem_of_l_pow_mul (ne_zero_of_untilt hϖ) m n ?_
    rw [h1, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (l_mem_Iw ϖ) n) ha
  have h3 := Ideal.mem_map_of_mem (WittVector.constantCoeff (p := l) (R := OCb l)) h2
  have h4 : Ideal.map (WittVector.constantCoeff (p := l) (R := OCb l)) (Iw ϖ) ≤ Ideal.span {ϖ ^ (l - 1)} := by
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      cc_natCast_l, map_pow, cc_teich, Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq]
  rw [Ideal.map_pow] at h3
  have h5 := Ideal.pow_right_mono h4 n h3
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at h5
  exact h5
end GlobalTheory.AcrisMuBound
