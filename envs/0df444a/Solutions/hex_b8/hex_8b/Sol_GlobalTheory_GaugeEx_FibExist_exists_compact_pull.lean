-- Prove2me | solution 1 for GlobalTheory.GaugeEx.FibExist.exists_compact_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:15:18.288131+00:00
-- url     : https://prove2.me/submissions/27115ea3-24b4-49c2-b273-f648655586f3

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_GaugeEx_FibExist_continuousOn_inverse
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
variable [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R]
variable {V : Type} [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
  [MeasurableSpace V] [BorelSpace V]
omit [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
namespace GlobalTheory.GaugeEx.FibExist
theorem _root_.solution (ho : IsOpenUnits R) {S : Set R} (hS : IsCompact S) {s : R → R}
    (hs : ContinuousOn s S) (hu : ∀ u ∈ S, IsUnit (s u)) {K : Set V} (hK : IsCompact K) :
    ∃ K' : Set V, IsCompact K' ∧ ∀ u ∈ S, ∀ x, s u • x ∈ K → x ∈ K' := by
  refine ⟨(fun p : R × V => p.1 • p.2) '' (((fun u => Ring.inverse (s u)) '' S) ×ˢ K),
    ((hS.image_of_continuousOn ((continuousOn_inverse ho).comp hs hu)).prod hK).image
      continuous_smul, fun u hu' x hx => ⟨(_, s u • x), ⟨⟨u, hu', rfl⟩, hx⟩, ?_⟩⟩
  show Ring.inverse (s u) • s u • x = x
  rw [smul_smul, Ring.inverse_mul_cancel _ (hu u hu'), one_smul]
end GlobalTheory.GaugeEx.FibExist
