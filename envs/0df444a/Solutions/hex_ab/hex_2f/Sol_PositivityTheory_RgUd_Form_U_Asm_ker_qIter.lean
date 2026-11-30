-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.ker_qIter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:35.166316+00:00
-- url     : https://prove2.me/submissions/dc39efde-010e-44a4-b187-a43623502206

import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_62.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_QIterSurjective
import Theorems.hex_57.hex_11.Thm_GlobalTheory_CompanionTheory_BZMirStep_MirUin_step
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_CompanionTheory_BZMirStep_derUnipM_decomp
import Theorems.hex_de.hex_38.Thm_GlobalTheory_CompanionTheory_BZMirStep_levi_step
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CompanionTheory_BZMirStep_twKer_twAct_eq_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} :
    ∀ (j : ℕ) (τ : MRep k (n + j)),
      LinearMap.ker ((twKer (iterPhi k ψ j τ).ρ (MirUin k n) 1).mkQ ∘ₗ qIter k ψ j τ) =
        twKer τ.ρ (derUnipM k (n + j) n) (derCharM k ψ (n + j) n)
  | 0, τ => by
    exact (Submodule.ker_mkQ _).trans (GlobalTheory.T.mirabolic_twisted_kernel_derivative_zero k ψ n τ.V τ.ρ)
  | j + 1, τ => by
    obtain ⟨e, hle⟩ := GlobalTheory.CompanionTheory.BZMirStep.twKer_twAct_eq_map τ.ρ (MirUin k (n + j + 1)) (mirChar k ψ (n + j)) _
      (levi_stab ψ (n + j)) (derUnipM k (n + j) n) (derCharM k ψ (n + j) n) (derUnipM k (n + j + 1) n)
      (derCharM k ψ (n + j + 1) n) (GlobalTheory.CompanionTheory.BZMirStep.MirUin_step ψ (Nat.le_add_right n j))
      (GlobalTheory.CompanionTheory.BZMirStep.levi_step ψ (Nat.le_add_right n j)) (GlobalTheory.CompanionTheory.BZMirStep.derUnipM_decomp (Nat.le_add_right n j))
    have ih := solution ψ j (MRep.phiM k ψ τ)
    show LinearMap.ker (((twKer (iterPhi k ψ j (MRep.phiM k ψ τ)).ρ (MirUin k n) 1).mkQ ∘ₗ
      qIter k ψ j (MRep.phiM k ψ τ)) ∘ₗ (twKer τ.ρ (MirUin k (n + j + 1)) (mirChar k ψ (n + j))).mkQ) = _
    refine (LinearMap.ker_comp _ _).trans ?_
    rw [ih]
    have e' : twKer (MRep.phiM k ψ τ).ρ (derUnipM k (n + j) n) (derCharM k ψ (n + j) n) =
        (twKer τ.ρ (derUnipM k (n + j + 1) n) (derCharM k ψ (n + j + 1) n)).map
          (twKer τ.ρ (MirUin k (n + j + 1)) (mirChar k ψ (n + j))).mkQ := e
    rw [e']
    exact (Submodule.comap_map_mkQ _ _).trans (sup_eq_right.2 hle)
end PositivityTheory.RgUd.Form.U.Asm
