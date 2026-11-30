-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirJac.derRep_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:19.814485+00:00
-- url     : https://prove2.me/submissions/0f6a6a87-24e2-41ea-a123-0f4318fe9a9c

import Mathlib
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Theorems.hex_3d.hex_92.Thm_GlobalTheory_CompanionTheory_BZMirJac_ker_comp_mkQ
import Theorems.hex_a7.hex_1c.Thm_GlobalTheory_CompanionTheory_BZMirJac_unipRad_le_derUnip
import Theorems.hex_43.hex_bc.Thm_GlobalTheory_CompanionTheory_BZMirJac_derUnip_decomp
import Theorems.hex_87.hex_22.Thm_GlobalTheory_CompanionTheory_BZMirJac_derChar_eq_one_of_mem_unipRad
import Theorems.hex_24.hex_cf.Thm_GlobalTheory_CompanionTheory_BZMirJac_derChar_emb
import Theorems.hex_75.hex_60.Thm_P2M_GlobalTheory_CompanionTheory_BZMirJac_jacU__eq_twAct_740a3b445b24
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CompanionTheory_BZMirStep_twKer_twAct_eq_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZMirJac
theorem _root_.solution {n t N : ℕ} (ψ : AddChar k Circle) (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) :
    ∃ q : V →ₗ[ℂ] TwJacquet (jacU₂ (stdSum h) π) (rightUnip k n t) (rightWhit k ψ n t), Function.Surjective q ∧
      LinearMap.ker q = twKer π (derUnip k N n) (derChar k ψ N n) ∧
      ∀ g v, q (π (emb₂ k (stdSum h) (g, 1)) v) = derRep k ψ h π g (q v) := by
  obtain ⟨e, hle⟩ := GlobalTheory.CompanionTheory.BZMirStep.twKer_twAct_eq_map π (unipRad k (two (stdSum h))) 1 (emb₂ k (stdSum h))
    (emb_stab h) (rightUnip k n t) (rightWhit k ψ n t) (derUnip k N n) (derChar k ψ N n)
    (fun u => ⟨unipRad_le_derUnip h u.2, derChar_eq_one_of_mem_unipRad ψ h _ u.2⟩)
    (fun a => ⟨emb_mem_derUnip h a, derChar_emb ψ h a⟩) (derUnip_decomp h)
  rw [← jacU₂_eq_twAct h π] at e
  refine ⟨Submodule.mkQ _ ∘ₗ Submodule.mkQ _, (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _), ?_,
    fun g v => rfl⟩
  exact ker_comp_mkQ _ _ _ ((Submodule.ker_mkQ _).trans e) hle
end GlobalTheory.CompanionTheory.BZMirJac
