-- Prove2me | solution 2 for GlobalTheory.LvT.StabOrder.finite_and_prime_le_frm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:07.857275+00:00
-- url     : https://prove2.me/submissions/e41eba8d-1f12-4fa6-82a5-7fcb052b8f52

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_37.hex_cd.Thm_GlobalTheory_LvT_StabOrder_exists_embed_deco
import Theorems.hex_a7.hex_57.Thm_Formalism_L2_Col_DecoSet_finite_stabilizer
import Theorems.hex_4a.hex_58.Thm_Formalism_L2_Col_DecoSet_prime_le_of_dvd_card
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E
import Theorems.hex_05.hex_42.Thm_Formalism_L2_Col_posStar_of_conj
import Theorems.hex_64.hex_69.Thm_Formalism_L2_Col_prime_le_of_dvd_card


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
variable {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 F.E))}
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (Λ : LevFam F.E F.K n SG) (Θ : LevQFam F.E F.K n Q) (p : DecoF F.E n ST SG Q)
    {G : Type} [Group G] (j : G →* FrmG Λ Θ) (hj : Function.Injective j) (hfix : ∀ g, j g • p = p) :
    Finite G ∧ ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ 2 * F.f * n + 1 := by
  obtain ⟨φ, hφ⟩ := exists_embed_deco Λ Θ p j hj hfix
  haveI := DecoSet.finite_stabilizer (posStar_of_conj hF.conjE) p.deco
  refine ⟨Finite.of_injective φ hφ, fun q hq hd => ?_⟩
  have h := DecoSet.prime_le_of_dvd_card p.deco _ le_rfl hq (hd.trans (Subgroup.card_dvd_of_injective φ hφ))
  rwa [hF.finrank_E] at h
end GlobalTheory.LvT.StabOrder
