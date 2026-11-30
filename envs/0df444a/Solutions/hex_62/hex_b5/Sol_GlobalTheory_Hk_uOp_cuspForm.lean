-- Prove2me | solution 1 for GlobalTheory.Hk.uOp_cuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:11:49.493034+00:00
-- url     : https://prove2.me/submissions/782ea767-4e84-44ad-b60c-8254df5accef

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAtStatement
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableHeckeOperatorsExplicitStatement
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitSlashInvariantGamma1InterGStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitEqSumSlashStatement
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsZeroAtFinsetSum
import Theorems.hex_0a.hex_b6.Thm_GlobalTheory_Hk_isZeroAt_finset_sum
import Theorems.hex_d9.hex_2a.Thm_GlobalTheory_T_cuspForm_gamma1InterGamma0_slash_rat_isZeroAt
import Theorems.hex_2d.hex_ed.Thm_GlobalTheory_T_heckeUOperatorExplicit_eq_sum_slash
import Theorems.hex_96.hex_76.Thm_GlobalTheory_T_heckeUOperatorExplicit_slash_invariant_gamma1InterGamma0
import Theorems.hex_40.hex_3a.Thm_GlobalTheory_T_mdifferentiable_heckeOperatorsExplicit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution : ∀ (N l q : ℕ) (k : ℤ), 0 < N → 0 < l → q.Prime → q ∣ N * l →
    ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, ∃ g : CuspForm (GlobalTheory.Hk.lev N l) k, ⇑g = GlobalTheory.Hk.uOp q ⇑f := by
  intro N l q k hN hl hq hqd f
  have hinv : ∀ γ ∈ GlobalTheory.Hk.lev N l, (⇑f) ∣[k] γ = ⇑f := fun γ hγ =>
    SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩
  have hU := GlobalTheory.T.heckeUOperatorExplicit_slash_invariant_gamma1InterGamma0 N l q k (⇑f) hN hl hq hqd hinv
  refine ⟨{ toFun := GlobalTheory.Hk.uOp q ⇑f
            slash_action_eq' := fun A hA => by
              obtain ⟨A, hA, rfl⟩ := hA
              exact hU A hA
            holo' := (GlobalTheory.T.mdifferentiable_heckeOperatorsExplicit q k 1 (⇑f) hq.pos (CuspFormClass.holo f)).1
            zero_at_cusps' := fun {c} hc => by
              rw [GlobalTheory.T.heckeUOperatorExplicit_eq_sum_slash q k (⇑f) hq.pos]
              exact isZeroAt_finset_sum _ c k _ fun j _ =>
                GlobalTheory.T.cuspForm_gamma1InterGamma0_slash_rat_isZeroAt N l k _ hN hl (by simp [Matrix.det_fin_two_of]; exact_mod_cast hq.pos) f c hc }, rfl⟩
end GlobalTheory.Hk
