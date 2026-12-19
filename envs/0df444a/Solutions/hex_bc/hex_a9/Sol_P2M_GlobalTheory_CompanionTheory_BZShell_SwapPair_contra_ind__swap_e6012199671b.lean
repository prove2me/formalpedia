-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_contra_ind__swap_e6012199671b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:32:57.782947+00:00
-- url     : https://prove2.me/submissions/2e7182c4-0965-4c8e-aab5-7335df5b0698

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_6c.hex_b5.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_comp_invT_equiv_contra
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_extTensor_swap
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_f1.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZShell.SwapPair
theorem _root_.solution {r t N : ℕ} (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W)
    (hs₁ : IsSmooth π₁) (hi₁ : π₁.IsIrreducible) (hs₂ : IsSmooth π₂) (hi₂ : π₂.IsIrreducible)
    (h : r + t = N) (h' : t + r = N) (hX : (ind₂ (stdSum h) (extTensor π₁ π₂)).IsIrreducible) :
    Nonempty ((contra (ind₂ (stdSum h) (extTensor π₁ π₂))).Equiv
      (ind₂ (stdSum h') (extTensor (contra π₂) (contra π₁)))) := by
  have hA := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm
  have Gx := nonempty_comp_invT_equiv_contra π₁ (hA k _ _ _ hs₁ hi₁) hi₁
  have Gy := nonempty_comp_invT_equiv_contra π₂ (hA k _ _ _ hs₂ hi₂) hi₂
  have T := nonempty_extTensor_swap π₁ π₂
  have K := ind₂_swap_equiv_comp_invT (k := k) (stdSum h) (stdSum h') (extTensor π₁ π₂)
  have GX := nonempty_comp_invT_equiv_contra (ind₂ (stdSum h) (extTensor π₁ π₂))
    (hA k N _ _ (isSmooth_parInd _ _) hX) hX
  exact Gx.elim fun gx => Gy.elim fun gy => T.elim fun τ => K.elim fun κ => GX.elim fun gX =>
    ⟨gX.symm.trans (κ.symm.trans (ind₂Equiv _ (τ.trans (extTensorCongr gy gx))))⟩
end GlobalTheory.CompanionTheory.BZShell.SwapPair
