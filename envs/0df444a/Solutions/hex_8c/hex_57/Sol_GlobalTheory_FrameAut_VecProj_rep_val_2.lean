-- Prove2me | solution 2 for GlobalTheory.FrameAut.VecProj.rep_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:11.878833+00:00
-- url     : https://prove2.me/submissions/3e4df875-bc2f-415a-bc3a-ae98be39c718

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_88.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleEquivariantProjection
import Definitions.hex_d5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteUnitaryFinitePointsExistsOpenCompactStatement
import Definitions.hex_d4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalVectorValuedDefiniteUnitaryFormStatement
import Definitions.hex_9a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutRepUSpanValues
import Definitions.hex_88.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairing
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_AbelianExp_HolOn_post
import Theorems.hex_48.hex_39.Thm_GlobalTheory_RelExp_HolAt_post

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.FrameAut GlobalTheory.FrameAut.VecProj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Type} [AddCommGroup S] [Module ℂ S]
theorem solution (ρ : Representation ℂ (infU E n) S) (k : finU E n) (f : forms ρ) :
    (rep ρ k f).1 = post E n S k f.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rep; try unfold post; first | rfl | simp_all | ring | omega | grind | aesop)
