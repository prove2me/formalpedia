-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SatakeVectors.Core.evT_piTensor_locRepU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:15:55.265259+00:00
-- url     : https://prove2.me/submissions/2b26353d-20eb-4ac8-bf74-b300bfd72eb1

import Definitions.hex_c4.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatDefs
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreB
import Definitions.hex_b5.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreC
import Definitions.hex_02.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCoreD
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
import Definitions.hex_3d.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCore
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_31.hex_1b.Thm_PositivityTheory_Rg_Rs_SatakeVectors_Core_evT_tprod
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SatakeVectors
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open PositivityTheory.Rg.Rs.SatakeVectors.Core
namespace PositivityTheory.Rg.Rs.SatakeVectors.Core
theorem _root_.solution {c : ℕ} {n : Fin c → ℕ} (w : HeightOneSpectrum (𝓞 E)) (U : ∀ i, Submodule ℂ (Sm E (n i)))
    (hst : ∀ i (g : GL (Fin (n i)) (Af E)), ∀ ψ ∈ U i, finRep E (n i) g ψ ∈ U i) (x : ∀ i, GA E (n i))
    (μ : ∀ i, GL (Fin (n i)) (w.adicCompletion E)) (v : ⨂[ℂ] i, U i) :
    evT (fun i => evAt (U i) (x i)) (piTensor (fun i => locRepU w (U i) (hst i)) μ v) =
      evT (fun i => evAt (U i) (x i * finGL E (n i) (locGL E (n i) w (μ i)))) v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r ψ =>
    rw [map_smul, map_smul, map_smul, piTensor_tprod, evT_tprod, evT_tprod]
    rfl
  | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
end PositivityTheory.Rg.Rs.SatakeVectors.Core
