-- Prove2me | solution 1 for GlobalTheory.ThK.MidJac.detInd_irreducible_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:40.357841+00:00
-- url     : https://prove2.me/submissions/3d0b3c73-5822-46fa-b379-2dd4f95842de

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProduct
import Definitions.hex_9e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissible
import Definitions.hex_ce.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIrreducibleAdmissible
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_ThK_MidJac_isIrreducible_of_repEquiv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Published_BernsteinUnitaryProductIrreducible_detRep_hyp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ba.hex_8b.Thm_GlobalTheory_ThK_MidJac_isAdmissible_detInd
import Theorems.hex_98.hex_b0.Thm_P2M_GlobalTheory_DetIndProd_detInd_equiv_prod__1f853d6c8bdb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJac
namespace GlobalTheory.ThK.MidJac
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (x x' : ℕ) (α β : kˣ →* ℂˣ), GlobalTheory.KSplit.IsSmU α → GlobalTheory.KSplit.IsSmU β →
    (GlobalTheory.ThK.MidJac.detInd x x' α β).IsIrreducible ∧ GlobalTheory.PRep.IsAdmissible (GlobalTheory.ThK.MidJac.detInd x x' α β) := by
  intro hK k _ _ _ _ x x' α β hα hβ
  refine ⟨?_, GlobalTheory.ThK.MidJac.isAdmissible_detInd k x x' α β⟩
  obtain ⟨e⟩ := GlobalTheory.DetIndProd.detInd_equiv_prod₂ k x x' α β
  have h₁ := GlobalTheory.Published.BernsteinUnitaryProductIrreducible.detRep_hyp (k := k) x hα.1 hα.2
  have h₂ := GlobalTheory.Published.BernsteinUnitaryProductIrreducible.detRep_hyp (k := k) x' hβ.1 hβ.2
  have hP : (prod₂ (detRep (Fin x) α) (detRep (Fin x') β)).IsIrreducible :=
    hK.base.bernsteinUnitaryProductIrreducible k x x' ℂ ℂ _ _ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
  exact isIrreducible_of_repEquiv e.symm hP
end GlobalTheory.ThK.MidJac
