-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.kernelsOver_of_thHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:28:42.94007+00:00
-- url     : https://prove2.me/submissions/5349a025-33f7-47ea-ae1c-03adf9c6ca56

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
import Theorems.hex_aa.hex_64.Thm_GlobalTheory_Mem_Col2_KerRat_chTh_ok_of_thHyp
import Theorems.hex_51.hex_b7.Thm_GlobalTheory_Mem_Col2_KerRat_anaStep_of_thHyp
import Theorems.hex_30.hex_bc.Thm_GlobalTheory_Mem_Col2_KerRat_kernelsOver_of_ok
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_a8.Thm_GlobalTheory_Mem_Col2_AmbIn_amb_eq_ambOf
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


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
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (u : B.Word) (a : I.ι) (hT : ThHypAt I l Z u a) : KernelsOver I l h u a := by
  have h1 : ThHyp (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u (B.R.m - 2) := by
    rw [ColIn.A, AmbIn.amb_eq_ambOf B (I.cols l) Z.W Z.V Z.S Z.N Z.G]
    exact hT.2.2
  exact kernelsOver_of_ok I l h hJ u a (chTh_ok_of_thHyp (Pr := B.primes X) B.wts I.A u l.pr (h.idx_ok a) h1) fun i hi =>
    ⟨(anaStep_of_thHyp (Pr := B.primes X) B.wts I.A u h.hm h1 hi).1, (anaStep_of_thHyp (Pr := B.primes X) B.wts I.A u h.hm h1 hi).2.1⟩
end GlobalTheory.Mem.Col2.KerRat
