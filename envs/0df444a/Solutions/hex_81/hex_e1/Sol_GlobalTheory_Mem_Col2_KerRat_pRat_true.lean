-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.pRat_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:50.241823+00:00
-- url     : https://prove2.me/submissions/2299c17e-9b03-4337-a938-d1631e4a7837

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5c.hex_a8.Thm_GlobalTheory_LvT_BuiltChain_weights_ok
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_Mem_Base_wts_isOk
import Theorems.hex_6a.hex_5a.Thm_GlobalTheory_Mem_Col2_KerRat_exists_lower_embF
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {I} {u : B.Word} {a : I.ι}
variable (u a)
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution : (I.fm l u a).PRat := by
  have hw := LvT.BuiltChain.weights_ok (I.perIn u a) (B.hcW u) B.fields.emb
    fun τ => congrArg RowPar.sg (B.wts_isOk.hc_row u τ).symm
  exact fun x => exists_lower_embF (I.perIn u a) (l.per u a) (fun τ => (hw τ).1) (fun τ => (hw τ).2) ((l.fmL u a).fam _)
    (l.fmL u a).famP x
end GlobalTheory.Mem.Col2.KerRat
