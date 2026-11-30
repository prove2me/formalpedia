-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.comb_lem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:24:49.772485+00:00
-- url     : https://prove2.me/submissions/20bed791-e863-44ce-bf37-5548e5193002

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_19.hex_d9.Thm_GlobalTheory_CompanionTheory_MirLevi_cInd_top
import Theorems.hex_70.hex_8f.Thm_GlobalTheory_CompanionTheory_MirLevi_twist_equiv
import Theorems.hex_7c.hex_57.Thm_GlobalTheory_CompanionTheory_MirLevi_equiv_of_lin
import Theorems.hex_0b.hex_8d.Thm_GlobalTheory_CompanionTheory_MirLevi_final_match
import Theorems.hex_a2.hex_8d.Thm_GlobalTheory_CompanionTheory_MirLevi_sm_rhoR
import Theorems.hex_34.hex_7a.Thm_GlobalTheory_CompanionTheory_MirLevi_phi_of_induced_rank_zero_equiv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
variable {t : ℕ} (τ : MRep k 0) (σ : GRep k (t + 1))
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (hσ : IsSmooth σ.ρ) :
    Nonempty ((twist (phiMinus k ψ (cInd (HPG k 0 (t + 1)) (rho0 τ σ) : Representation ℂ (Mir k (0 + t + 1)) _)) (dpowM (0 + t) (-1 / 2))).Equiv
      (cInd (MirabolicParabolic k 0 t) (rhoR τ σ))) :=
  ⟨((twist_equiv _ _ (dpowM (0 + t) (-1 / 2)) (phi_of_induced_rank_zero_equiv τ σ ψ hψ hσ)).some.trans
      (equiv_of_lin _ _ _ (final_match τ σ)).some).trans
    (cInd_top (MirabolicParabolic k 0 t) (mirabolicParabolic_zero_left_eq_top t) (rhoR τ σ) (sm_rhoR τ σ hσ) ((rhoR τ σ).comp (iotaG t)) (fun x w => rfl)).some.symm⟩
end GlobalTheory.CompanionTheory.MirLevi
