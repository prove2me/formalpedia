-- Prove2me | solution 1 for MassDataIdxSteps.cong_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:24.603734+00:00
-- url     : https://prove2.me/submissions/b39fb685-9bb3-4319-8a72-55c57e916c79

import Definitions.hex_be.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVHA
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Definitions.hex_8e.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjWeightVectorZero
import Definitions.hex_51.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitLatticeBasisExists
import Theorems.hex_8f.hex_cb.Thm_MassDataIdxSteps_zmod_comp
import Theorems.hex_ae.hex_ca.Thm_MassDataIdxSteps_pair1
import Theorems.hex_bf.hex_22.Thm_P2M_MassDataIdxSteps_psiV_hA__d3ebf7ac3cb0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hL : LatBasis X p θ (reindex₂ X p Q))
    (x y : Formalism.L2.SG.HidaSetting.VA X.B.I) (d : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F)
    (h : ZMod' X.B.I X.B.g (hA X.B.I x y - d)) :
    ∃ z : OvA X p, crd2 X p θ Q (PI.FinKW.vecV X.B.I p.1 x) ⬝ᵥ crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 y) =
      (θ (PI.FinKW.psiV X.B.I p.1 d)).1 + ((gOf p : ℕ) : FpX X p) * (z : FpX X p) := by
  obtain ⟨z, hz⟩ := (zmod_comp X p θ Q hL _ h).1
  refine ⟨z, ?_⟩
  rw [pair1 X p θ Q hθ, ← psiV_hA']
  rw [map_sub, map_sub, Prod.fst_sub] at hz
  linear_combination hz
end MassDataIdxSteps
