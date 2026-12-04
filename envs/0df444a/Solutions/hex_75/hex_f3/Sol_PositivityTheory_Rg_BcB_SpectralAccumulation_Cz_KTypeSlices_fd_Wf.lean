-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.fd_Wf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:58:07.889921+00:00
-- url     : https://prove2.me/submissions/ca32406e-fdb2-4e30-a7ac-b60dc690d188

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_d9.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
import Theorems.hex_af.hex_d8.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_fd_rsp_lt
import Theorems.hex_b6.hex_6c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_w_Wf_eq
import Theorems.hex_a3.hex_44.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_w_fd_iSup
import Theorems.hex_d0.hex_2d.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_w_fd_DL
import Theorems.hex_4c.hex_41.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_w_fd_DR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {N : ℕ} {W : Submodule ℂ (Kinf E N → ℂ)}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
theorem _root_.solution (hW : FiniteDimensional ℂ W) (n : ℕ) : FiniteDimensional ℂ (Wf N W n) := by
  induction h : N - n using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    rw [w_Wf_eq]
    have h1 : FiniteDimensional ℂ (topW N W n) := by
      rcases eq_or_ne n N with rfl | hn
      · have e : topW n W n = W := by
          unfold topW
          rw [dif_pos rfl]
        rw [e]
        exact hW
      · have e : topW N W n = ⊥ := by
          unfold topW
          rw [dif_neg hn]
        rw [e]
        infer_instance
    have h2 : FiniteDimensional ℂ ↥(⨆ (s : Fin (N + 1)) (_ : 0 < (s : ℕ) ∧ n + s ≤ N), DL n s (Wf N W (n + s)) :
        Submodule ℂ (Kinf E n → ℂ)) :=
      w_fd_iSup _ fun s => w_fd_iSup _ fun hs => by
        have := ih (N - (n + s)) (by omega) (n + s) rfl
        exact w_fd_DL _ _ _
    have h3 : FiniteDimensional ℂ ↥(⨆ (s : Fin (N + 1)) (_ : 0 < (s : ℕ) ∧ (s : ℕ) + n ≤ N),
        DR s n (Wf N W (s + n)) : Submodule ℂ (Kinf E n → ℂ)) :=
      w_fd_iSup _ fun s => w_fd_iSup _ fun hs => by
        have := ih (N - (s + n)) (by omega) (s + n) rfl
        exact w_fd_DR _ _ _
    have : FiniteDimensional ℂ (w_pre N W n) := by
      unfold w_pre
      infer_instance
    exact fd_rsp_lt _
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
