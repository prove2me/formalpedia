-- Prove2me | solution 1 for GlobalTheory.AcrisMuBound.mem_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:34.303545+00:00
-- url     : https://prove2.me/submissions/895e83c0-d694-4cb0-8f02-112218fdefeb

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
import Theorems.hex_e1.hex_21.Thm_GlobalTheory_AcrisMuBound_l_dvd_sub_teich
import Theorems.hex_21.hex_64.Thm_GlobalTheory_TiltAlgClosed_dvd_of_untilt_dvd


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
theorem _root_.solution {ϖ : OCb l} (hϖ : ϖ.untilt = (l : Per.OC l)) {x : Ainf l} (hx : Per.θ l x = 0) :
    x ∈ Ideal.span {(l : Ainf l)} ⊔ Ideal.span {WittVector.teichmuller l ϖ} := by
  obtain ⟨z, hz⟩ := l_dvd_sub_teich x
  have h1 : (WittVector.constantCoeff x).untilt = -((l : Per.OC l) * Per.θ l z) := by
    have := congrArg (Per.θ l) hz
    rw [map_sub, hx, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at this
    linear_combination -this
  obtain ⟨c, hc⟩ : ϖ ∣ WittVector.constantCoeff x :=
    GlobalTheory.TiltAlgClosed.dvd_of_untilt_dvd (by rw [hϖ, h1]; exact (Dvd.intro _ rfl).neg_right)
  have h2 : x = (l : Ainf l) * z + WittVector.teichmuller l ϖ * WittVector.teichmuller l c := by
    rw [← map_mul, ← hc, ← hz]; ring
  rw [h2]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
end GlobalTheory.AcrisMuBound
