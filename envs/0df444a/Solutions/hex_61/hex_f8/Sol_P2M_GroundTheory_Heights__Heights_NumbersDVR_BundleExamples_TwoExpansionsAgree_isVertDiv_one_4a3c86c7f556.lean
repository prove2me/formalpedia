-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isVertDiv_one_4a3c86c7f556
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:01.968417+00:00
-- url     : https://prove2.me/submissions/0dcdb802-e221-4df2-83ae-ca320eecc3d0

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_e6.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisRest
import Definitions.hex_df.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinDivDiffExpansion
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_55.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_TwoExpansionsExample
import Theorems.hex_a5.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isMultiHomog_one_d50085518e97
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.TwoExpansionsAgree
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.TwoExpansionsAgree
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type}
    [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι O)} (hP : P.IsPrime)
    (b : K → ℤ) : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsVertDiv O P (b - b) 1 1 := by
  have h1 : ∀ W : Ideal (MRing ι O), W.IsPrime → (1 : MRing ι O) ∉ W :=
    fun W hW h => hW.ne_top ((Ideal.eq_top_iff_one W).mpr h)
  refine ⟨⟨fun _ => 0, fun _ => 0, isMultiHomog_one, isMultiHomog_one, fun k => by simp⟩,
    h1 P hP, h1 P hP, fun W hW _ _ => ⟨1, 1, ⟨_, isMultiHomog_one⟩, ⟨_, isMultiHomog_one⟩,
      h1 W hW.1, h1 W hW.1, by simp⟩⟩
end GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.TwoExpansionsAgree
