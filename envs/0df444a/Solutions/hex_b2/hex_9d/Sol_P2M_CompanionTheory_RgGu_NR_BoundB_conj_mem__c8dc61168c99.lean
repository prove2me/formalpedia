-- Prove2me | solution 1 for P2M_CompanionTheory_RgGu_NR_BoundB_conj_mem__c8dc61168c99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:41:48.486489+00:00
-- url     : https://prove2.me/submissions/67fe5404-2efd-4cd7-897c-4a92f004c50d

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfFixedMemSpanTranslates
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Mathlib
import Definitions.hex_3b.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvectorLiftOfSurjectionStatement
import Definitions.hex_b5.hex_d0.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
import Theorems.hex_4e.hex_c9.Thm_CompanionTheory_RgGu_NR_BoundB_conj_mem
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel Matrix
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.BoundB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.NR.BoundB
theorem _root_.solution (d : ℕ) (t : kˣ) (ht : valuation k (t : k) ≤ 1) {m : ℕ} {z : GL (Fin (d + d)) k}
    (hz : z ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k (d + d) m ⊓
      GroundTheory.Automorphic.Parabolic.oppositeUnipotentRadical k (d + d) (blk (blk2 d))) :
    (Zt d t)⁻¹ * z * Zt d t ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k (d + d) m := by
  obtain ⟨hz1, hz2⟩ := Subgroup.mem_inf.1 hz
  have hz1' := Subgroup.inv_mem _ hz1
  have hz2' := Subgroup.inv_mem _ hz2
  rw [GroundTheory.Automorphic.GLnLocal.mem_congruenceSubgroup_iff, GroundTheory.Automorphic.GLnLocal.mem_integralGL_iff]
  refine ⟨⟨fun i j => (conj_mem d t ht hz1 hz2 i j).2, fun i j => ?_⟩, fun i j => (conj_mem d t ht hz1 hz2 i j).1⟩
  have e : ((Zt d t)⁻¹ * z * Zt d t)⁻¹ = (Zt d t)⁻¹ * z⁻¹ * Zt d t := by group
  rw [e]
  exact (conj_mem d t ht hz1' hz2' i j).2
end CompanionTheory.RgGu.NR.BoundB
