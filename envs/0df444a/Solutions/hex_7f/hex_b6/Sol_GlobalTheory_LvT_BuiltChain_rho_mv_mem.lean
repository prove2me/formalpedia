-- Prove2me | solution 1 for GlobalTheory.LvT.BuiltChain.rho_mv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:13:04.869412+00:00
-- url     : https://prove2.me/submissions/069f0a0f-5c74-4231-939e-e85df1c708ae

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_9c.hex_d0.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_NotPtIntZeroTarget
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
namespace GlobalTheory.LvT.BuiltChain
theorem _root_.solution {n : ℕ} (S : GStep E K n) (lam : ι → DomWeight n) (h : (S.fam emb lam).Ok) (x : S.FormsK emb lam h)
    (hx : x ∈ (S.hlat emb lam h).L) (b : S.β) (d : S.D b) :
    S.rho emb lam b (S.mv b d) (x.1 (S.cl b d)) ∈ delAtr emb lam (S.Lsh b d) := by
  have h1 : delAtr emb lam (S.Lsh b (S.mv b d • S.rep (S.cl b d))) =
      (delAtr emb lam (S.Lsh b (S.rep (S.cl b d)))).map ((S.rho emb lam b (S.mv b d)).restrictScalars (𝓞 K)) :=
    (h b).del_smul (S.mv b d) (S.rep (S.cl b d))
  rw [S.mv_smul] at h1
  rw [h1]
  exact Submodule.mem_map_of_mem (hx (S.cl b d))
end GlobalTheory.LvT.BuiltChain
