-- Prove2me | solution 1 for GlobalTheory.T.exists_E_pow_mul_frob_mem_rightDivisorSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:33:24.094477+00:00
-- url     : https://prove2.me/submissions/8d52c0af-580d-46f5-ad2d-754d54458d58

import Mathlib
import Definitions.hex_4e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEPowMulFrobMemRightDivisorSet
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_2d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEPowMulFrobMemRightDivisorSetStatement
import Theorems.hex_eb.hex_0b.Thm_GlobalTheory_BK_Hom_exists_E_pow_mul_frob_mem_rdivSet
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (κ : Type) [Fintype κ] [DecidableEq κ] (P : PhiMod O K l e a ι) (Q : PhiMod O K l e a κ) (F : GlobalTheory.BK.Hom P Q), ∃ M : ℕ, ∀ τ, ∀ h ∈ F.rdivSet (τ - 1), E K l e ^ M * frob K l h ∈ F.rdivSet τ := by
  first | exact @GlobalTheory.BK.Hom.exists_E_pow_mul_frob_mem_rdivSet | exact GlobalTheory.BK.Hom.exists_E_pow_mul_frob_mem_rdivSet | (intros; apply GlobalTheory.BK.Hom.exists_E_pow_mul_frob_mem_rdivSet <;> assumption)
end _root_.GlobalTheory.T
