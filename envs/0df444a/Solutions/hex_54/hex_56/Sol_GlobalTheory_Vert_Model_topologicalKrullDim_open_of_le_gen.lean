-- Prove2me | solution 1 for GlobalTheory.Vert.Model.topologicalKrullDim_open_of_le_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:00:07.469968+00:00
-- url     : https://prove2.me/submissions/f88944ec-9fca-4bbe-bae2-eb0ae58e680a

import Mathlib
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Definitions.hex_76.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_51.hex_33.Thm_GlobalTheory_PositivityModel_genericPoint_mem
import Theorems.hex_75.hex_16.Thm_GlobalTheory_QCoh_topologicalKrullDim_mono
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_f5.hex_81.Thm_GlobalTheory_Vert_Model_exists_chart_trdeg_eq_relDim
import Theorems.hex_6a.hex_fa.Thm_GlobalTheory_Vert_Model_topologicalKrullDim_gen
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
open TensorProduct
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
attribute [local instance] Algebra.TensorProduct.rightAlgebra
namespace GlobalTheory.Vert.Model
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (M : GlobalTheory.Vert.Model O) (V : M.X.Opens), V ≤ M.gen →
    (V : Set M.X).Nonempty → topologicalKrullDim (V : Set M.X) = M.relDim := by
  intro O _ _ _ M V hV hne
  refine le_antisymm ((QCoh.topologicalKrullDim_mono hV).trans_eq (topologicalKrullDim_gen O M)) ?_
  have hη : genericPoint M.X ∈ (V : Set M.X) := by
    obtain ⟨x, hx⟩ := hne
    exact VB.genericPoint_mem hx
  obtain ⟨A, _, _, _, _, _, j, _, hr, -, hA⟩ :=
    exists_chart_trdeg_eq_relDim M (V : Set M.X) V.isOpen hη
  have := IsLocalization.tensorRight (S := A) (FractionRing O) (nonZeroDivisors O)
  have hemb := j.isOpenEmbedding.isEmbedding.comp
      (PrimeSpectrum.localization_comap_isEmbedding (FractionRing O ⊗[O] A)
        (Algebra.algebraMapSubmonoid A (nonZeroDivisors O)))
  rw [← ringKrullDim_genericFibre_eq O (FractionRing O) hA,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← topologicalKrullDim_eq_of_isEmbedding hemb rfl]
  refine QCoh.topologicalKrullDim_mono ?_
  rintro _ ⟨p, rfl⟩
  exact hr ⟨_, rfl⟩
end GlobalTheory.Vert.Model
