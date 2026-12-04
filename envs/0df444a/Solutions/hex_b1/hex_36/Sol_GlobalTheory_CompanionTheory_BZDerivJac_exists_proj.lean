-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZDerivJac.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:25.79311+00:00
-- url     : https://prove2.me/submissions/c1a439a1-0c1e-4c30-902b-c903c1f4f1ce

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Theorems.hex_57.hex_11.Thm_GlobalTheory_CompanionTheory_BZMirStep_MirUin_step
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_CompanionTheory_BZMirStep_derUnipM_decomp
import Theorems.hex_de.hex_38.Thm_GlobalTheory_CompanionTheory_BZMirStep_levi_step
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CompanionTheory_BZMirStep_twKer_twAct_eq_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_T_mirabolic_twisted_kernel_derivative_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDerivJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZDerivJac
theorem _root_.solution (ψ : AddChar k Circle) (n : ℕ) : ∀ (j : ℕ) (τ : MRep k (n + j)),
    ∃ p : τ.V →ₗ[ℂ] (iterPhi k ψ j τ).V, Function.Surjective p ∧
      (∀ (m : Mir k n) (v : τ.V), p (τ.ρ (embM k n j m) v) = (iterPhi k ψ j τ).ρ m (p v)) ∧
      (twKer τ.ρ (derUnipM k (n + j) n) (derCharM k ψ (n + j) n)).map p ≤
        twKer (iterPhi k ψ j τ).ρ (MirUin k n) 1
  | 0, τ => ⟨LinearMap.id, Function.surjective_id, fun _ _ => rfl, by
      rintro _ ⟨y, hy, rfl⟩
      exact (GlobalTheory.T.mirabolic_twisted_kernel_derivative_zero k ψ n τ.V τ.ρ).ge hy⟩
  | j + 1, τ => by
    obtain ⟨p, hp, hq, hk⟩ := solution ψ n j (MRep.phiM k ψ τ)
    have hnm : n ≤ n + j := Nat.le_add_right n j
    obtain ⟨e, -⟩ := GlobalTheory.CompanionTheory.BZMirStep.twKer_twAct_eq_map τ.ρ (MirUin k (n + j + 1)) (mirChar k ψ (n + j)) _
      (levi_stab ψ (n + j)) (derUnipM k (n + j) n) (derCharM k ψ (n + j) n) (derUnipM k (n + j + 1) n)
      (derCharM k ψ (n + j + 1) n) (GlobalTheory.CompanionTheory.BZMirStep.MirUin_step ψ hnm) (GlobalTheory.CompanionTheory.BZMirStep.levi_step ψ hnm)
      (GlobalTheory.CompanionTheory.BZMirStep.derUnipM_decomp hnm)
    refine ⟨p ∘ₗ (twKer τ.ρ (MirUin k (n + j + 1)) (mirChar k ψ (n + j))).mkQ,
      hp.comp (Submodule.mkQ_surjective _), fun m v => hq m (Submodule.Quotient.mk v), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hk (Submodule.mem_map_of_mem (e.ge (Submodule.mem_map_of_mem hy)))
end GlobalTheory.CompanionTheory.BZDerivJac
