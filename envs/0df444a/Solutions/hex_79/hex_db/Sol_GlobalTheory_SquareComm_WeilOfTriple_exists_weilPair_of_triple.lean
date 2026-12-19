-- Prove2me | solution 1 for GlobalTheory.SquareComm.WeilOfTriple.exists_weilPair_of_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:37:50.133586+00:00
-- url     : https://prove2.me/submissions/db29a5a9-3f06-4e1e-97b3-cb62b9f688d4

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTriple
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTripleStatement
import Definitions.hex_5b.hex_ea.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_WeilRepresentationSquareComm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bf.hex_db.Thm_GlobalTheory_SquareSt_Model_exists_weil_of_isTriple
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SquareComm GlobalTheory.SquareComm.WeilOfTriple
namespace GlobalTheory.SquareComm.WeilOfTriple
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (W W₁ X : HSp D) (α β : (AE D)ˣ →* Circle), IsTriple W W₁ X α β →
      ∃ (ωA : WRep W X) (ωB : WRep W₁ X), IsWeil ψ true W X β (β / α) ωA ∧ IsWeil ψ false W₁ X α (α / β) ωB := by
  intro hP D ψ hψ W W₁ X α β h
  obtain ⟨⟨ωA, hA⟩, ⟨ωB, hB⟩⟩ :=
    GlobalTheory.SquareSt.Model.exists_weil_of_isTriple hP.weilRepresentationUnitaryPair hψ h
  exact ⟨ωA, ωB, hA, hB⟩
end GlobalTheory.SquareComm.WeilOfTriple
