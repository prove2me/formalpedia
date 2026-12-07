-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.kernelsOver_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:28:14.536858+00:00
-- url     : https://prove2.me/submissions/5dc8a670-2b90-4d9a-b9e6-74b9e7e37f0c

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Theorems.hex_30.hex_bc.Thm_GlobalTheory_Mem_Col2_KerRat_kernelsOver_of_ok
import Theorems.hex_b7.hex_74.Thm_GlobalTheory_LvT_Built_KMap_laHyp_of_vecP
import Theorems.hex_54.hex_68.Thm_P2M_GlobalTheory_ChainTheta_chTh_ok_of_colIn__7894ae06d6bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open GlobalTheory.Mem GlobalTheory.Mem.Chr Formalism.MainNotions
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (I) (l : I.Laws)
variable (Z : TC.Later B (I.cols l))
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (hT : FamilyLaws I l Z) (u : B.Word) (a : I.ι) : KernelsOver I l h u a :=
  kernelsOver_of_ok I l h hJ u a (ChainTheta.chTh_ok_of_colIn' B _ Z.W Z.V Z.S Z.N Z.G I h hJ hT.1 hT.2 a u) fun i _ =>
    LvT.Built.KMap.laHyp_of_vecP I _ Z.W Z.V Z.S Z.N Z.G h hT.2 a u i (i + 1)
end GlobalTheory.Mem.Col2.KerRat
