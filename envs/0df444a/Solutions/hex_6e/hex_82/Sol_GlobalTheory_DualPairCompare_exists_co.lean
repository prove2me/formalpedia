-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.exists_co
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:37.79198+00:00
-- url     : https://prove2.me/submissions/ec660765-4a5a-425a-9903-ec8d48be258b

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Theorems.hex_48.hex_87.Thm_GlobalTheory_DualPairCompare_exists_coordA
import Theorems.hex_19.hex_95.Thm_GlobalTheory_DualPairCompare_continuous_reAt
import Theorems.hex_2c.hex_db.Thm_GlobalTheory_DualPairCompare_realAd_reAt
import Theorems.hex_4b.hex_5e.Thm_GlobalTheory_DualPairCompare_finPart_realPt
import Theorems.hex_90.hex_00.Thm_GlobalTheory_DualPairCompare_parts_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DualPairCompare
theorem _root_.solution (D : D7) : ∃ co : AE D →+ (InfinitePlace D.host.F → ℝ) × (InfinitePlace D.host.F → ℝ),
    Continuous co ∧ (∀ z, infPart D (z - GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realPt D (co z)) = 0) ∧
      ∀ z, finPart D z = 0 → GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realPt D (co z) = z := by
  obtain ⟨α, β, hα, hβ, h⟩ := exists_coordA D
  let r : AF D.host.F →+ (InfinitePlace D.host.F → ℝ) := (reAt D).comp (AddMonoidHom.fst _ _)
  have hr : Continuous r := (continuous_reAt D).comp continuous_fst
  let co := (r.comp α.toAddMonoidHom).prod (r.comp β.toAddMonoidHom)
  have k : ∀ z, infPart D (z - GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realPt D (co z)) = 0 := by
    intro z
    have e : GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realPt D (co z) = pairA D.host.F (α z).1 0 ⊗ₜ[D.host.F] (1 : D.host.E) +
        pairA D.host.F (β z).1 0 ⊗ₜ[D.host.F] D.host.xi0 := by
      rw [← realAd_reAt, ← realAd_reAt]
      rfl
    rw [RingHom.map_sub, e, sub_eq_zero]
    conv_lhs => rw [h z]
    rw [RingHom.map_add, RingHom.map_add]
    rfl
  refine ⟨co, (hr.comp hα).prodMk (hr.comp hβ), k, fun z hz => ?_⟩
  exact (sub_eq_zero.1 (parts_zero D _ (k z) (by rw [RingHom.map_sub, hz, finPart_realPt, sub_zero]))).symm
end GlobalTheory.DualPairCompare
