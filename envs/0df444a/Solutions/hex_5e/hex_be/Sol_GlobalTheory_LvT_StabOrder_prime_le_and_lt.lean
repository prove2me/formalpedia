-- Prove2me | solution 1 for GlobalTheory.LvT.StabOrder.prime_le_and_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:06:44.415006+00:00
-- url     : https://prove2.me/submissions/f94cefb7-073f-4ada-ab12-be5112361b63

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_ac.hex_53.Thm_GlobalTheory_LvT_StabOrder_prime_le_of_embed
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) {n : ℕ} (hn : n ≤ R.N R.m)
    (Γ : Subgroup (UF F.E n)) [Finite Γ] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card Γ) :
    p ≤ 2 * F.f * R.N R.m + 1 ∧ 2 * F.f * R.N R.m + 1 < Pr.T u := by
  refine ⟨?_, hS.T_big u⟩
  have h := prime_le_of_embed ((UF F.E n).subtype.comp Γ.subtype)
    (Subtype.val_injective.comp Subtype.val_injective) hp hd
  rw [hF.finrank_E] at h
  exact h.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ hn))
end GlobalTheory.LvT.StabOrder
