-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.sum_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:34.094117+00:00
-- url     : https://prove2.me/submissions/5c1cac04-5b14-4209-a2dd-c9b2b5eb93b9

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_9e.hex_c2.Thm_GlobalTheory_DownLift_SplitGen_theta_heis
import Theorems.hex_a0.hex_ad.Thm_GlobalTheory_DownLift_SplitGen_psi_down_up
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_88.hex_ec.Thm_GlobalTheory_DownLift_GenFinite_theta_sum
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_7f.hex_a2.Thm_GlobalTheory_SplitScalar_half_fin
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_24.hex_ec.Thm_GlobalTheory_SplitScalar_sum_reps_invariant
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitScalar
namespace GlobalTheory.DownLift.SplitGen
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {k : ℕ} (hk : 0 < k) {R : Finset (WO S T)}
    (hR : ∀ u ∈ R, u ∈ latUp S T k ∧ IsHalf (cA D e) u)
    (hR' : ∀ u ∈ latUp S T k, IsHalf (cA D e) u → ∃! v, v ∈ R ∧ u - v ∈ latDown S T k) {g : WO S T → ℂ}
    (hg : IsThetaFunO ψ S T g) (hfix : ∀ u ∈ latDown S T k, IsHalf e u ∨ IsHalf (cA D e) u → heisO ψ S T u g = g) :
    IsThetaFunO ψ S T (∑ u ∈ R, heisO ψ S T u g) ∧
      (∀ a ∈ latUp S T k, IsHalf (cA D e) a → heisO ψ S T a (∑ u ∈ R, heisO ψ S T u g) = ∑ u ∈ R, heisO ψ S T u g) ∧
      (∀ a ∈ latDown S T k, IsHalf e a → heisO ψ S T a (∑ u ∈ R, heisO ψ S T u g) = ∑ u ∈ R, heisO ψ S T u g) ∧
      ∀ ℓ, InvForm ψ S T e ℓ → ℓ (∑ u ∈ R, heisO ψ S T u g) = R.card * ℓ g := by
  have he' := isSplitIdem_conj he
  refine ⟨theta_sum _ _ g hg fun u hu => theta_heis hψ hg (half_fin he' (hR u hu).2),
    fun a ha ha' => sum_reps_invariant he' hR hR' (fun d hd _ hd' => hfix d hd (Or.inr hd')) ha ha',
    fun a ha ha' => ?_, fun ℓ hℓ => ?_⟩
  · rw [heisO_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [heisO_comm, psi_down_up hψ he hk ha ha' (hR u hu).1 (hR u hu).2, one_smul, hfix a ha (Or.inl ha')]
  · rw [map_sum, Finset.sum_congr rfl fun u hu => hℓ u (hR u hu).2 g hg, Finset.sum_const, nsmul_eq_mul]
end GlobalTheory.DownLift.SplitGen
