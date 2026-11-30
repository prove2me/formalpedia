-- Prove2me | solution 1 for GlobalTheory.PairOrbit.tsum_latAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:32:14.595528+00:00
-- url     : https://prove2.me/submissions/c72dc7dd-d8a7-42c5-93eb-7e3ebb643011

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
import Theorems.hex_41.hex_b4.Thm_GlobalTheory_PairOrbit_mem_latAt
import Theorems.hex_f0.hex_48.Thm_GlobalTheory_PairOrbit_vecHom_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.PairOrbit
theorem _root_.solution (L : Submodule (𝓞 E) (Fin j → E)) {g : MatInf E j} (hg : 0 < detNorm E j g)
    (Φ : VecInf E j → ENNReal) :
    ∑' x : {x : VecInf E j // x ∈ latAt E j L g ∧ x ≠ 0}, Φ x.1 =
      ∑' y : {y : Fin j → E // y ∈ L ∧ y ≠ 0}, Φ (vecAt y.1 g) := by
  let φ : {y : Fin j → E // y ∈ L ∧ y ≠ 0} → {x : VecInf E j // x ∈ latAt E j L g ∧ x ≠ 0} := fun y =>
    ⟨vecAt y.1 g, (mem_latAt L g _).2 ⟨y.1, y.2.1, rfl⟩,
      fun h => y.2.2 (vecHom_injective hg (h.trans (vecHom g).map_zero.symm))⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => Subtype.ext (vecHom_injective hg (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨y, hy, h⟩ := (mem_latAt L g _).1 x.2.1
    refine ⟨⟨y, hy, ?_⟩, Subtype.ext h⟩
    rintro rfl
    exact x.2.2 (h.symm.trans (vecHom g).map_zero)
  exact ((Equiv.ofBijective φ hφ).tsum_eq fun x => Φ x.1).symm
end GlobalTheory.PairOrbit
