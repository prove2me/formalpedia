-- Prove2me | solution 1 for PositivityTheory.Gud.Symm.Pf.contragredient_pair_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:53.185785+00:00
-- url     : https://prove2.me/submissions/541986e7-4b4c-4aa8-9931-b3fe7be05451

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
import Theorems.hex_84.hex_35.Thm_PositivityTheory_Gud_Symm_Pf_conjEquiv_trans_equiv
import Theorems.hex_5f.hex_7b.Thm_PositivityTheory_Gud_Symm_Pf_equiv_trans_conjEquiv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_CompanionTheory_ZcDual_dualCl_eq
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_a1.hex_5b.Thm_GlobalTheory_LocGL_IrrGL_tw_of
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_b4.hex_29.Thm_PositivityTheory_RgGu_NR_conjDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
open PositivityTheory.RgGu.NR (ConjEquiv)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.ProdFlatten

namespace PositivityTheory.Gud.Symm.Pf
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (δ : IrrGL k) (hu : IsUnitarisable δ.rep) (s : ℝ) :
    C1 (δ.nu s) ((Zc.dualCl δ).nu s) := by
  have hs : IsSmooth (twist (contra δ.rep) (detChar (Fin δ.1) (absPow k (s : ℂ)))) :=
    isSmooth_twist (isSmooth_contra _) (isSmoothChar_absPow _).detChar
  have hi : (twist (contra δ.rep) (detChar (Fin δ.1) (absPow k (s : ℂ)))).IsIrreducible :=
    isIrreducible_twist (GlobalTheory.CompanionTheory.ZcDual.isIrreducible_contra hA _ δ.2.rep.smooth δ.2.rep.irr) _
  refine ⟨δ.1, (δ.nu s).2, (IrrGL.of _ hs hi).2, rfl, ?_, ?_⟩
  · show _ = IrrGL.of _ hs hi
    rw [GlobalTheory.CompanionTheory.ZcDual.dualCl_eq hA, IrrGL.nu, IrrGL.tw_of]
  · exact conjEquiv_trans_equiv (equiv_trans_conjEquiv (IrrGL.twEquiv δ (absPow k (s : ℂ)) (isSmoothChar_absPow _)).symm
      (PositivityTheory.RgGu.NR.conjDual k δ.1 _ δ.rep δ.2.rep.smooth δ.2.rep.irr hu s)) (IrrGL.equivOf _ hs hi)
end PositivityTheory.Gud.Symm.Pf
