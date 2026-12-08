-- Prove2me | solution 1 for GlobalTheory.VReal.biTheta_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:40.971697+00:00
-- url     : https://prove2.me/submissions/0ecd9318-bc72-4bca-b0e5-f6a561412059

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmooth
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctions
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContraction
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_VReal_biTheta_add
import Theorems.hex_b9.hex_7b.Thm_GlobalTheory_VReal_biTheta_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_28.hex_f5.Thm_GlobalTheory_FrComb_biTheta_combL
import Theorems.hex_d7.hex_de.Thm_GlobalTheory_FrComb_biTheta_combR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VReal
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.VReal
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {A S A' : HSp D} (o : BiOp A S A')
    (ho : ∀ i, IsFinComb (o.u i) ∧ IsFinComb (o.u' i)) {C : WO A S → WO S A' → ℂ} (hC : IsBiTheta ψ A S A' C) :
    IsBiTheta ψ A S A' (o.app ψ C) := by
  unfold BiOp.app
  exact Finset.sum_induction _ (IsBiTheta ψ A S A') (fun f g hf hg => biTheta_add hf hg) biTheta_zero
    fun i _ => GlobalTheory.FrComb.biTheta_combL hψ (GlobalTheory.FrComb.biTheta_combR hψ hC (ho i).2) (ho i).1
end GlobalTheory.VReal
