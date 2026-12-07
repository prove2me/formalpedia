-- Prove2me | solution 1 for GlobalTheory.JacLineGL.frob_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:04.314611+00:00
-- url     : https://prove2.me/submissions/23d7db3e-6331-425e-bf46-4a4f396791c2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquetStatement
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
import Theorems.hex_21.hex_91.Thm_GlobalTheory_JacLineGL_frob_apply
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KSplit GlobalTheory.RankFibre GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ} {α β : kˣ →* ℂˣ} {P P₁ : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
  (π : Representation ℂ (GL (Fin (a + (b + 2))) k) P) (σ : Representation ℂ (GL (Fin (a + b)) k) P₁)
  (E : P ≃ₗ[ℂ] indSp a (b + 2) α β) (E₁ : P₁ ≃ₗ[ℂ] indSp a b α β)
namespace GlobalTheory.JacLineGL
theorem _root_.solution (φ : indSp a (b + 2) α β →ₗ[ℂ] indSp a b α β) (f : indSp a (b + 2) α β) :
    φ f = E₁ (frob π E E₁ φ (E.symm f) 1) := by
  rw [frob_apply, map_one, Module.End.one_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
end GlobalTheory.JacLineGL
