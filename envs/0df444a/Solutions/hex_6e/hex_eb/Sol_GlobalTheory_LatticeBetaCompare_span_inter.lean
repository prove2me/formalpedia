-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.span_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:26.345566+00:00
-- url     : https://prove2.me/submissions/1f059808-6f4e-4608-bb67-1270e774252a

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_exists_smul_mem_of_mem_span_fraction
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (Λ : Lat E n) : Submodule.span E (Λ.inter : Set (Fin n → E)) = ⊤ := by
  rw [eq_top_iff, ← (Lat.std E n).span_top, Submodule.span_le]
  intro x hx
  obtain ⟨d, hd, h⟩ := exists_smul_mem_of_mem_span_fraction (K := E) Λ.L x (Λ.span_top ▸ Submodule.mem_top)
  have h3 : d • x ∈ Submodule.span E (Λ.inter : Set (Fin n → E)) :=
    Submodule.subset_span ⟨(stdMod E n).smul_mem d hx, h⟩
  have h4 := Submodule.smul_mem _ ((algebraMap (𝓞 E) E d)⁻¹) h3
  rwa [← algebraMap_smul E d, inv_smul_smul₀ (by simpa using hd)] at h4
end GlobalTheory.LatticeBetaCompare
