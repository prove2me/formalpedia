-- Prove2me | solution 1 for GroundTheory.Global.decompositionMulEquiv_restrictScalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:29:58.924019+00:00
-- url     : https://prove2.me/submissions/e6338790-f70f-41fa-89a2-b01d14d3a04d

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
  (u : HeightOneSpectrum (𝓞 (fixedField H))) (w : HeightOneSpectrum (𝓞 L))
variable [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion
namespace GroundTheory.Global
theorem _root_.solution
    (τ : MulAction.stabilizer Gal(L/fixedField H) w.asIdeal) :
    decompositionMulEquiv v w ⟨(((fixedFieldMulEquiv H).symm τ : H) : Gal(L/K)),
        coe_symm_fixedFieldMulEquiv_mem_stabilizer H w τ⟩ =
      (decompositionMulEquiv u w τ).restrictScalars (v.adicCompletion K) := by
  refine algEquiv_ext_adicCompletion v w (continuous_decompositionAlgEquiv v w _)
    (by exact continuous_decompositionAlgEquiv u w τ) fun x ↦ ?_
  rw [decompositionMulEquiv_apply, AlgEquiv.restrictScalars_apply, decompositionMulEquiv_apply,
    decompositionToLocal_algebraMap, decompositionToLocal_algebraMap]
  rfl
end GroundTheory.Global
