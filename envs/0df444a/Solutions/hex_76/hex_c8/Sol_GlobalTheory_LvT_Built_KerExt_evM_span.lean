-- Prove2me | solution 1 for GlobalTheory.LvT.Built.KerExt.evM_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:34:48.226971+00:00
-- url     : https://prove2.me/submissions/95032ae3-f77c-4478-bf51-540b4686f9e1

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianLatticeChartFamilyLawBasis
import Definitions.hex_5f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPointKernelRealisedModels
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_da.hex_d6.Thm_Formalism_L2_Col_span_evV
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.KerExt
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.KerExt
theorem _root_.solution : Submodule.span ℂ (Set.range (evM R)) = ⊤ := by
  apply Submodule.map_injective_of_injective M.Val.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  exact (span_evV B.emb 1 (B.lam i) D.what₂.embLL).trans R.val_eq.symm
end GlobalTheory.LvT.Built.KerExt
