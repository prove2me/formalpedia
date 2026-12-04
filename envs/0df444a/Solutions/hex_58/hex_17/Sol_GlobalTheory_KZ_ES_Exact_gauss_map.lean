-- Prove2me | solution 1 for GlobalTheory.KZ.ES.Exact.gauss_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:46:53.668499+00:00
-- url     : https://prove2.me/submissions/114910df-2d20-42e4-9a97-7e6e90485179

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
import Theorems.hex_b8.hex_8e.Thm_GlobalTheory_KZ_ES_Exact_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact
namespace GlobalTheory.KZ.ES.Exact
theorem _root_.solution {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] (φ : K →ₐ[F] L)
    {W : ValuationSubring K} {W' : ValuationSubring L} (h : ∀ x, φ x ∈ W' ↔ x ∈ W) (t : K) (V : ValuationSubring F) :
    Gauss (φ t) V W' ↔ Gauss t V W := by
  unfold Gauss
  refine and_congr (forall_congr' fun a => ?_) (forall_congr' fun P => ?_)
  · rw [← φ.commutes, h]
  · rw [Polynomial.aeval_algHom_apply]
    exact imp_congr Iff.rfl (imp_congr Iff.rfl (eq_one_iff (φ : K →+* L) h _))
end GlobalTheory.KZ.ES.Exact
