-- Prove2me | solution 1 for GlobalTheory.FockBaseChange.aPlus_dir_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:01.769803+00:00
-- url     : https://prove2.me/submissions/00c9e102-68bf-4af2-910f-31ff235cff1f

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_fb.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorBasisChangeEqSubstitution
import Theorems.hex_33.hex_7f.Thm_GlobalTheory_FockBaseChange_aPlus_dir_add
import Theorems.hex_80.hex_30.Thm_GlobalTheory_FockBaseChange_aPlus_dir_smul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.CompactHowe Matrix Complex
open scoped TensorProduct Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockBaseChange
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.FockIndep
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
include hψ hθ
namespace GlobalTheory.FockBaseChange
theorem _root_.solution {ι : Type} (τ : D.what₂.Tau) (s : Finset ι) (z : ι → Matrix (Fin T.rank) (Fin S.rank) ℂ)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    aPlus (heisO ψ S T) θ τ (cplxO 1 1) (∑ i ∈ s, z i) f = ∑ i ∈ s, aPlus (heisO ψ S T) θ τ (cplxO 1 1) (z i) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := aPlus_dir_smul hψ hθ τ 0 0 hf
    rwa [zero_smul, zero_smul] at this
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, aPlus_dir_add hψ hθ τ _ _ hf, ih]
end GlobalTheory.FockBaseChange
