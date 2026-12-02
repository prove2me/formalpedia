-- Prove2me | solution 1 for GlobalTheory.HeckeP.mem_range_map_subtype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:15:35.582871+00:00
-- url     : https://prove2.me/submissions/b759f618-34ab-4c1b-b3f2-5e0f761815f3

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_1a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableConjRangeGLSubringStatement
import Definitions.hex_58.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicIntegersQuotPrimePowOfFiniteDimStatement
import Definitions.hex_9d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePowStatement
import Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegersStatement
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPiStatement
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.HeckeP
namespace GlobalTheory.HeckeP
theorem _root_.solution {B : Type} [CommRing B] (R : Subring B) {n : ℕ} (g : GL (Fin n) B) :
    g ∈ (GeneralLinearGroup.map R.subtype).range ↔
      (∀ i j, (g : Matrix (Fin n) (Fin n) B) i j ∈ R) ∧
        ∀ i j, ((g⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) i j ∈ R := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · exact ((h : Matrix (Fin n) (Fin n) R) i j).2
    · rw [← map_inv]; exact ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j |>.2
  · rintro ⟨h1, h2⟩
    let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨_, h1 i j⟩
    let M' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨_, h2 i j⟩
    have hinj : Function.Injective (fun X : Matrix (Fin n) (Fin n) R => X.map R.subtype) :=
      fun X Y e => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun e i) j)
    have hM : M.map R.subtype = (g : Matrix (Fin n) (Fin n) B) := by ext i j; rfl
    have hM' : M'.map R.subtype = ((g⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) := by ext i j; rfl
    have e1 : M * M' = 1 := hinj (by
      show (M * M').map R.subtype = (1 : Matrix (Fin n) (Fin n) R).map R.subtype
      rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.mul_inv)
    have e2 : M' * M = 1 := hinj (by
      show (M' * M).map R.subtype = (1 : Matrix (Fin n) (Fin n) R).map R.subtype
      rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.inv_mul)
    exact ⟨⟨M, M', e1, e2⟩, Units.ext hM⟩
end GlobalTheory.HeckeP
