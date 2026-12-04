-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.BoundB.avL_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:00:54.488207+00:00
-- url     : https://prove2.me/submissions/39c940a1-b4ae-468d-b969-921497a23f80

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfFixedMemSpanTranslates
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Mathlib
import Definitions.hex_3b.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvectorLiftOfSurjectionStatement
import Definitions.hex_b5.hex_d0.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
import Theorems.hex_5a.hex_b3.Thm_CompanionTheory_RgGu_NR_BoundB_avL_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_89.hex_01.Thm_GlobalTheory_HeckeAvg_fix_eq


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
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace CompanionTheory.RgGu.NR.BoundB
theorem _root_.solution (π : Representation ℂ G V) (K : Subgroup G) (H : Subgroup K) [Fintype (K ⧸ H)] {x : V}
    (hx : ∀ h ∈ H, π ((h : K) : G) x = x) (κ : G) (hκ : κ ∈ K) : π κ (avL π K H x) = avL π K H x := by
  classical
  rw [avL_apply, map_sum]
  let κ' : K := ⟨κ, hκ⟩
  have key : ∀ q : K ⧸ H, π κ (π ((q.out : K) : G) x) = π (((κ' • q).out : K) : G) x := by
    intro q
    rw [← Module.End.mul_apply, ← map_mul]
    have : ((κ * ((q.out : K) : G)) : G) = ((κ' * q.out : K) : G) := rfl
    rw [this]
    apply GlobalTheory.HeckeAvg.fix_eq hx
    rw [QuotientGroup.out_eq']
    show ((κ' * q.out : K) : K ⧸ H) = κ' • q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [Finset.sum_congr rfl fun q _ => key q]
  exact Fintype.sum_equiv (MulAction.toPerm κ') _ _ (fun q => rfl)
end CompanionTheory.RgGu.NR.BoundB
