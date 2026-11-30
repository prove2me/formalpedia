-- Prove2me | solution 1 for GlobalTheory.OverCompare.surjective_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:19:16.399657+00:00
-- url     : https://prove2.me/submissions/30f71cc4-278e-4b70-a419-063af20e4755

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.OverCompare
theorem _root_.solution {Λ : Submodule O (n → K)}
    {f : Λ →ₗ[O] IsLocalRing.ResidueField O} (hf : f ≠ 0) : Function.Surjective f := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hf
  intro m
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (m / f y)
  refine ⟨a • y, ?_⟩
  rw [map_smul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, ha]
  exact div_mul_cancel₀ _ hy
end GlobalTheory.OverCompare
