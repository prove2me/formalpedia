-- Prove2me | solution 1 for Formalism.L2.SG.Pf.prod_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:41.047417+00:00
-- url     : https://prove2.me/submissions/108951f8-4b44-45e4-8804-bd148f374208

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Theorems.hex_9a.hex_fb.Thm_Formalism_L2_SG_Pf_wt_ne_top
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (K0 : ℝ≥0∞) (hK0 : K0 ≠ ⊤)
    (a : X.B.I.Ginf → ℝ≥0∞) (ha1 : ∀ x, a x ≤ 1) (Cf : Set X.B.I.Gf) (hμf : X.B.μf Cf ≠ ⊤) :
    ∫⁻ y, K0 * (wt X u y.1 * a y.1) * Cf.indicator 1 y.2 ∂(X.B.I.muA X.B.μf) ≤
      K0 * (∫⁻ x, wt X u x * a x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)) * X.B.μf Cf := by
  have hfin : ∀ x, K0 * (wt X u x * a x) ≠ ⊤ := fun x =>
    ENNReal.mul_ne_top hK0 (ENNReal.mul_ne_top (wt_ne_top X u x) (ne_top_of_le_ne_top ENNReal.one_ne_top (ha1 x)))
  unfold AutInst.muA
  calc ∫⁻ y, K0 * (wt X u y.1 * a y.1) * Cf.indicator 1 y.2 ∂((Measure.pi fun v => Formalism.REAL.muG (X.B.I.ε v)).prod X.B.μf)
      ≤ ∫⁻ x, ∫⁻ z, K0 * (wt X u x * a x) * Cf.indicator 1 z ∂X.B.μf ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) :=
        lintegral_prod_le _
    _ ≤ ∫⁻ x, K0 * (wt X u x * a x) * X.B.μf Cf ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
        refine lintegral_mono fun x => ?_
        rw [lintegral_const_mul' _ _ (hfin x)]
        exact mul_le_mul' le_rfl (lintegral_indicator_one_le Cf)
    _ = K0 * (∫⁻ x, wt X u x * a x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)) * X.B.μf Cf := by
        rw [lintegral_mul_const' _ _ hμf, lintegral_const_mul' _ _ hK0]
end Formalism.L2.SG.Pf
