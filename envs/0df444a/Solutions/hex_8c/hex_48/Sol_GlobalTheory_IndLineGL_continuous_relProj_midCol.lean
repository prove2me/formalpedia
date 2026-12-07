-- Prove2me | solution 1 for GlobalTheory.IndLineGL.continuous_relProj_midCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:43.761745+00:00
-- url     : https://prove2.me/submissions/f5903023-dc7e-4d46-8818-735572d0c98c

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_30.hex_53.Thm_GlobalTheory_SmGL_ProdIrr_continuous_leviProj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {c : Fin 3 → ι → Type} [∀ j i, Fintype (c j i)] [∀ j i, DecidableEq (c j i)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable (g : ∀ j, (Σ i, c j i) ≃ Fin (blk3 m j)) (ρ : Representation ℂ (∀ j, Levi k (c j)) X)
namespace GlobalTheory.IndLineGL
theorem _root_.solution : Continuous (relProj k g) :=
  continuous_pi fun j => (ProdIrr.continuous_leviProj (g j)).comp
    (((continuous_apply j).comp continuous_subtype_val).subtype_mk fun p : relParab k g => p.2 j trivial)
end GlobalTheory.IndLineGL
