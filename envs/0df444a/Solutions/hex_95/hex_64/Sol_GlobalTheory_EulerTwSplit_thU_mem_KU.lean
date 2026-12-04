-- Prove2me | solution 1 for GlobalTheory.EulerTwSplit.thU_mem_KU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:28:17.085487+00:00
-- url     : https://prove2.me/submissions/087db69e-10cc-4d90-b008-0d7955f56146

import Mathlib
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGL
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizer
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocGLMemKglob
import Theorems.hex_ca.hex_c5.Thm_GlobalTheory_EulerTwSplit_thF_mem_Kglob
import Theorems.hex_ad.hex_c7.Thm_GlobalTheory_EulerTwSplit_pc_thU
import Theorems.hex_f8.hex_97.Thm_GlobalTheory_EulerTwU_mem_Kglob_iff
import Theorems.hex_56.hex_05.Thm_GlobalTheory_EulerTwU_pc_gam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTwSplit
open GlobalTheory.EulerTw GlobalTheory.EulerTwU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTwSplit
theorem _root_.solution {u : Pl E} {z : Gam E n u} (hz : z ∈ KU E n u) : thU E n u z ∈ KU E n u := by
  rw [show KU E n u = (Kglob E n).subgroupOf (Gam E n u) from rfl, Subgroup.mem_subgroupOf] at hz ⊢
  rw [mem_Kglob_iff] at hz ⊢
  intro v
  by_cases hv : v ∈ orb E u
  · rw [pc_thU hv]
    exact (mem_Kglob_iff _).1 (thF_mem_Kglob ((mem_Kglob_iff _).2 hz)) v
  · rw [pc_gam _ hv]; exact one_mem _
end GlobalTheory.EulerTwSplit
