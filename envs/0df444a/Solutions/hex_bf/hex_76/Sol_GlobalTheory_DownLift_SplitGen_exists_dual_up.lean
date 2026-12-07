-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitGen.exists_dual_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:31.956479+00:00
-- url     : https://prove2.me/submissions/5762b731-6be7-4283-8709-23135c146b25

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
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_DownLift_SplitGen_lat_facts
import Theorems.hex_41.hex_82.Thm_GlobalTheory_DownLift_SplitGen_nsmul_invNat
import Theorems.hex_5c.hex_88.Thm_GlobalTheory_DownLift_SplitGen_isHalf_mul
import Theorems.hex_4a.hex_4e.Thm_GlobalTheory_DownLift_SplitGen_sympl_invNat
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_DownLift_SplitGen_mem_latUp
import Theorems.hex_ce.hex_73.Thm_GlobalTheory_DownLift_SplitGen_mem_latDown
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {k : ℕ} (hk : 0 < k) {x : WO S T}
    (hx : x ∉ latDown S T k) (hx' : IsHalf e x) :
    ∃ y ∈ latUp S T k, IsHalf (cA D e) y ∧ ψ (symplO S T x y) ≠ 1 := by
  by_contra hc
  push Not at hc
  refine hx (mem_latDown.2 ((lat_facts hψ S T he).2.2.2.1 _ (isHalf_mul _ hx') fun y hy hy' => ?_))
  rw [sympl_invNat]
  exact hc _ (by rwa [mem_latUp, nsmul_invNat hk]) (isHalf_mul _ hy')
end GlobalTheory.DownLift.SplitGen
