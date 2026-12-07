-- Prove2me | solution 1 for GlobalTheory.TrueGeo.OfLattice.iSup_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:53:28.308335+00:00
-- url     : https://prove2.me/submissions/5fb0e5a6-68f1-4cf4-86c0-0b6e4f1ebdc3

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfLattice
variable {F : Type} [Field F] [NumberField F]
variable [StarRing F]
omit [StarRing F]
namespace GlobalTheory.TrueGeo.OfLattice
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {E α : Type} [AddCommGroup E] [Module F E]
    [Module (𝓞 F) E] [IsScalarTower (𝓞 F) F E] (ℓ : E →ₛₗ[algebraMap F (AlgebraicClosure F)] AlgebraicClosure F)
    (u : α → E) {L : Submodule (𝓞 F) E} (hL : Submodule.span (𝓞 F) (Set.range u) = L)
    (h₁ : ∀ a, ℓ (u a) ∈ e.O) (h₂ : ∃ a, e.w (ℓ (u a)) = 1) (t : AlgebraicClosure F) :
    ⨆ x : L, e.w (ℓ x * t) = e.w t := by
  have key (x : E) (hx : x ∈ L) : ℓ x ∈ e.O := by
    rw [← hL] at hx
    induction hx using Submodule.span_induction with
    | mem z hz => obtain ⟨a, rfl⟩ := hz; exact h₁ a
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul a z _ hz =>
      rw [← algebraMap_smul F a z, map_smulₛₗ, smul_eq_mul]
      refine mul_mem ((e.mem_O _).2 ?_) hz
      rw [e.w_alg]
      exact IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_le_one (K := F) v
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) a
  have hle (x : L) : e.w (ℓ x * t) ≤ e.w t := by
    rw [map_mul]
    exact mul_le_of_le_one_left (e.w.nonneg t) ((e.mem_O _).1 (key x x.2))
  obtain ⟨a, ha⟩ := h₂
  refine le_antisymm (ciSup_le hle) ?_
  refine le_of_eq_of_le ?_ (le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩
    (⟨u a, hL ▸ Submodule.subset_span ⟨a, rfl⟩⟩ : L))
  rw [map_mul, ha, one_mul]
end GlobalTheory.TrueGeo.OfLattice
