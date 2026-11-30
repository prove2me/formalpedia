-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.covolume_blockBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:49:44.766622+00:00
-- url     : https://prove2.me/submissions/2a31214d-9b68-4604-b890-d4a84b63dc17

import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Theorems.hex_6f.hex_10.Thm_Formalism_L2_SG_Pf_Tau_blockBasis_apply
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
variable (I : AutInst) (j : ℕ)
variable {I j}
set_option maxRecDepth 20000
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution (R : InfinitePlace I.F → Matrix (Fin j) (Fin j) ℂ) (hR : ∀ v, (R v).det ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (blockBasis R hR))) =
      (∏ v, Complex.normSq (R v).det) * t8K I j := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain (blockBasis R hR) volume)]
  rw [Measure.real, ZSpan.measure_fundamentalDomain (blockBasis R hR) volume (t8B0 I j)]
  have hb : (t8B0 I j).det ⇑(blockBasis R hR) = LinearMap.det (t8T R) := by
    have : ⇑(blockBasis R hR) = t8T R ∘ ⇑(t8B0 I j) := funext fun p => blockBasis_apply R hR p
    rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [hb, blockLinear_det, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (Finset.prod_nonneg fun v _ => Complex.normSq_nonneg _)]
  rfl
end Formalism.L2.SG.Pf.Tau
