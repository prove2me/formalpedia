-- Prove2me | solution 1 for GlobalTheory.LvT.BuiltChain.weights_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:53.10553+00:00
-- url     : https://prove2.me/submissions/8c1a3342-864a-4684-8b61-6972d1acba77

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_9c.hex_d0.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_NotPtIntZeroTarget
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b2.hex_57.Thm_GlobalTheory_BranchMembers_members


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.BuiltChain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {E K ι : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K)
variable [StarRing E] [StarRing K] (σ : K →+* ℂ)
variable {R : Ranks} {I : ChainIn E K ι R} (Q : PerIn I) (hc : ι → HCParam R)
omit [StarRing K]
namespace GlobalTheory.LvT.BuiltChain
theorem _root_.solution (emb : ι → E →+* K) [StarRing K] (h : ∀ τ, Q.sg τ = (RowPar.of (hc τ)).sg) (τ : ι) :
    Br.Interlace (N_m_succ R) (lamT hc R.m τ) (Q.sgT τ) ∧ Br.SameShift (lamT hc R.m τ) (Q.sgT τ) := by
  classical
  let X : Fields := { F := ℚ, E := E, K := K, Tau := ι, emb := emb }
  let W : Wts X Unit R := ⟨fun τ => RowPar.of (hc τ), fun _ => hc, ∅⟩
  have := GlobalTheory.BranchMembers.members X Unit R W
    ⟨fun τ => ⟨hc τ, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ () τ
  unfold PerIn.sgT
  rw [h τ]
  exact this
end GlobalTheory.LvT.BuiltChain
