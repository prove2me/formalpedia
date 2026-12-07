-- Prove2me | solution 1 for GlobalTheory.BKGal.ValueFil.smul_TWincl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:02.985502+00:00
-- url     : https://prove2.me/submissions/d16116ae-5c44-417d-900b-d285a5c6407c

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_85.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparisonStatement
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMuPowSmulFrobeniusMemAinfStatement
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValueMemFiltrationZeroTame
import Theorems.hex_69.hex_11.Thm_GlobalTheory_BKGal_ValueFil_toB_tmul_pt
import Theorems.hex_c5.hex_03.Thm_P2M_GlobalTheory_BKGal_ValueFil_core___aB_86595ef5a8a2
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.ValueFil
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [NormedAlgebra ℚ_[l] K] [Algebra O K]
  {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.BKGal.ValueFil
theorem _root_.solution (C : GlobalTheory.MemLoc.Core l) (T : LocLat G ℚ_[l] K O) {d : Per.Bcris l}
    (hd : C.ι d ∈ Per.FilD l 0) (z : TW (OA l O) T) :
    ((1 : O) ⊗ₜ[ℤ_[l]] d : OB l O) • TWincl (toB l O) T z ∈ Submodule.span O {w : TW (OB l O) T |
      ∃ (β : Per.Bcris l) (x : ↥T.L.T), C.ι β ∈ Per.FilD l 0 ∧ w = ((1 : O) ⊗ₜ[ℤ_[l]] β) ⊗ₜ[O] x} := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | tmul c x =>
    change ((1 : O) ⊗ₜ[ℤ_[l]] d : OB l O) • (toB l O c ⊗ₜ[O] x) ∈ _
    rw [smul_tmul', smul_eq_mul]
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero, zero_tmul]; exact zero_mem _
    | tmul o w =>
      have e : ((1 : O) ⊗ₜ[ℤ_[l]] d : OB l O) * toB l O (o ⊗ₜ w) =
          o • ((1 : O) ⊗ₜ[ℤ_[l]] (d * Per.aB l w) : OB l O) := by
        rw [toB_tmul_pt, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, ← smul_tmul']
      refine Submodule.smul_mem _ o (Submodule.subset_span ⟨d * Per.aB l w, x, ?_, rfl⟩)
      rw [map_mul, core_ι_aB, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hd
    | add c c' hc hc' => rw [map_add, mul_add, add_tmul]; exact add_mem hc hc'
  | add z z' hz hz' => rw [map_add, smul_add]; exact add_mem hz hz'
end GlobalTheory.BKGal.ValueFil
