-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.phiBir_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:39:36.81308+00:00
-- url     : https://prove2.me/submissions/b649bae8-15d7-4289-b874-c86ced2809c1

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_fe.hex_28.Thm_GlobalTheory_Cartier_CartierDiv_BasePointFree_exists_ne_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_ProjSpace_aeval_ratio_surjective
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_cohOn_app_surjective
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
open ProjSpace
variable {i : Fin (Y.N + 1)} (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution : Y.phiBir (Y.hyp hi) (Set.range (Y.coordFn hi)) := by
  refine ⟨(Y.bpf_hyp hi).mem, (Y.bpf_hyp hi).exists_ne_zero, eq_top_iff.2 fun f _ => ?_⟩
  have hU : IsAffineOpen (Y.ι ⁻¹ᵁ chart F Y.N i) := (isAffineOpen_chart F Y.N i).preimage _
  have : Nonempty (Y.ι ⁻¹ᵁ chart F Y.N i :) := ⟨⟨_, hi⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen _ _ hU
  have key (a : Γ(Y.X, Y.ι ⁻¹ᵁ chart F Y.N i)) :
      algebraMap _ Y.Fn a ∈ ratioField F (Set.range (Y.coordFn hi)) := by
    obtain ⟨a, rfl⟩ := Y.ι.app_surjective _ (isAffineOpen_chart F Y.N i) a
    obtain ⟨g, rfl⟩ := aeval_ratio_surjective F Y.N i a
    have e := Y.aeval_coordFn hi g
    rw [chartHom, ← LB.resG_app, fnOf_resG] at e
    refine e ▸ (?_ : aeval (Y.coordFn hi) g ∈ _)
    clear e
    induction g using MvPolynomial.induction_on with
    | C a => rw [algHom_C]; exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩,
        by rw [coordFn_self]; exact one_ne_zero, by rw [coordFn_self, div_one]⟩)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Y.X, Y.ι ⁻¹ᵁ chart F Y.N i)) f
  exact div_mem (key a) (key b)
end GlobalTheory.ProjVar.Var
