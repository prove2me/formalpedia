-- Prove2me | solution 1 for GlobalTheory.GaugeEx.FibExist.exists_measurable_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:57:20.545919+00:00
-- url     : https://prove2.me/submissions/53bb6d0e-06ab-4a5f-8566-c564366b3044

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.GaugeEx.FibExist
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (y : Y) {U : Set X} (hU : IsOpen U)
    {f : X → Y} (hf : ContinuousOn f U) :
    ∃ g : X → Y, Measurable g ∧ (∀ x ∈ U, g x = f x) ∧ ∀ x ∉ U, g x = y := by
  classical
  exact ⟨U.piecewise f fun _ => y,
    hf.measurable_piecewise continuousOn_const hU.measurableSet,
    fun x hx => Set.piecewise_eq_of_mem _ _ _ hx, fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx⟩
end GlobalTheory.GaugeEx.FibExist
