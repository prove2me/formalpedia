-- Prove2me | solution 1 for GlobalTheory.BlockWindow.jointTB_of_jumpWindow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:25:49.149199+00:00
-- url     : https://prove2.me/submissions/37347c0d-2999-46ce-af9f-222d1e50d95c

import Mathlib
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_d0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowAndBlockExponentOfEmbeddingsStatement
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Definitions.hex_9e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldUnramified
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFinrankKs
import Definitions.hex_c2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_5b.hex_be.Thm_GlobalTheory_BridgeInertia_inertEq
import Theorems.hex_dd.hex_cb.Thm_GlobalTheory_HubLoc_card_emb
import Theorems.hex_71.hex_f7.Thm_GlobalTheory_HubLoc_localField_unramified
import Theorems.hex_87.hex_68.Thm_GlobalTheory_HubLoc_padicValNat_finrank_Ks
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_T_jumpWindow_and_blockExponent_of_embeddings
import Theorems.hex_59.hex_a5.Thm_GlobalTheory_bridge_finrank_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.BlockWindow
namespace GlobalTheory.BlockWindow
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (h₁ : ℕ), D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → D.R.t ≤ h₁ → GlobalTheory.BlockWindow.JumpWindow D i r π h₁ → GlobalTheory.BlockWindow.JointTB D HW F i r π h₁ h₁ (GlobalTheory.HubLoc.cBnum (D.nd.l i) h₁ D.R.t (4 * D.R.n * D.R.nV)) := by
  intro D HW F i r π h₁ hsm hq hd ht hJ
  have h2 : D.nd.l i ≠ 2 := fun e => hsm (e ▸ D.host.toHostRaw.two_mem_small)
  refine ⟨h2, fun w hw => ?_⟩
  obtain ⟨hK0, hK1, -⟩ := GlobalTheory.HubLoc.localField_unramified D i hsm hq hd w hw
  have hKur : (D.nbr i w hw).Kw.1 ≤ MaximalUnramifiedExtension (D.nd.l i) := by
    rw [← hK0]; exact inf_le_right
  refine ⟨GlobalTheory.BridgeInertia.inertEq D i w hw, hK1, fun CL h hs Y hc hY => ?_⟩
  have hs1 : (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs).W.s = 1 :=
    (HW (D.nd.l i)).W_s _ 1 _ hs
  have hell : LocalSituation.ell (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs) = D.nd.l i :=
    (D.loc (D.nd.l i)).PD_p _
  haveI : CharZero (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs).Qp :=
    inferInstanceAs (CharZero ℚ_[D.nd.l i])
  haveI : FiniteDimensional (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs).Qp
      (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs).K := (D.nbr i w hw).Kw.2
  have hcard : Nat.card (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥CL.1) =
      Module.finrank ℚ_[D.nd.l i] ↥(D.nbr i w hw).Kw.1 :=
    GlobalTheory.HubLoc.card_emb _ _ fun τ x => h ((D.nbr i w hw).LL_split τ x)
  have hdeg := GlobalTheory.bridge_finrank_le D i w hw
  obtain ⟨hv1, hv2⟩ := GlobalTheory.HubLoc.padicValNat_finrank_Ks (D.nd.l i) (D.nbr i w hw).Kw
  have hgK : LocalSituation.gK (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs) = 0 := by
    unfold LocalSituation.gK
    rw [hs1, hell]
    exact hv2 hKur
  have hvd : ∀ m : ℕ, 0 < m → LocalSituation.vdegMs (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs) m = m - 1 := by
    intro m hm
    unfold LocalSituation.vdegMs
    rw [hs1, hell]
    exact hv1 m hm
  have key := GlobalTheory.T.jumpWindow_and_blockExponent_of_embeddings (LocalSituation.sit D.loc HW (D.nd.l i) (D.locA (D.nd.l i)) (D.nbr i w hw).Kw 1 CL hs) Y h₁ D.R.nV (4 * D.R.n) D.R.t
    hs1 hcard hdeg hgK (hvd _ (by unfold LocalSituation.mN; omega)) ht (fun τ => by
      obtain ⟨U, hU1, hU2, hU3⟩ := hJ w hw CL h τ
      exact ⟨U, hU1, hU2, fun a ha => hU3 a (hY τ a ha)⟩)
  refine ⟨key.1, fun e he => (key.2 e he).trans (le_of_eq ?_)⟩
  rw [hell]
end GlobalTheory.BlockWindow
