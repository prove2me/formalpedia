-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.kp_dimV_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:12.155266+00:00
-- url     : https://prove2.me/submissions/1037c1c9-5c1f-4c52-bdce-2e990f574a3e

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_4e.hex_c2.Thm_Formalism_MainNotions_G_LatticeSystems_kp_ssIdx_nonempty
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_ea.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_kp_nuOf_antitone
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (Kf : Type) [Field Kf] {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hdom : IsDominant lam0) : 0 < dimV Kf lam0 := by
  classical
  have hV : Vsp Kf lam0 = Formalism.GradedWeylDivisibility.tensorLat Kf Kf
      (fun s => Formalism.GradedWeylDivisibility.dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s))) := by
    unfold Vsp
    congr 1
    funext s
    rw [if_pos (kp_lamAt_antitone lam0 hdom s)]
  have hb := fun s : Fin n' => Formalism.GradedWeylDivisibility.sSBasis Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s))
  choose b hb1 _ using hb
  have : IsFractionRing Kf Kf :=
    IsLocalization.of_le_isUnit (fun x hx => IsUnit.mk0 x (nonZeroDivisors.ne_zero hx))
  obtain ⟨hli, hsp⟩ := Formalism.GradedWeylDivisibility.tensorBasis Kf Kf (Fin n') (m + 1) (m + 1)
    (fun s => ↥(Formalism.GradedWeylDivisibility.ssIdx (m + 1) (m + 1) (nuOf (lamAt lam0 s))))
    (fun s => Formalism.GradedWeylDivisibility.dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s))) b
    (fun s => (hb1 s).1) (fun s => (hb1 s).2.1)
  have : ∀ s : Fin n', Fintype ↥(Formalism.GradedWeylDivisibility.ssIdx (m + 1) (m + 1) (nuOf (lamAt lam0 s))) :=
    fun s => (Formalism.GradedWeylDivisibility.sSIdxFinite (m + 1) (m + 1) (nuOf (lamAt lam0 s))).fintype
  have : ∀ s : Fin n', Nonempty ↥(Formalism.GradedWeylDivisibility.ssIdx (m + 1) (m + 1) (nuOf (lamAt lam0 s))) :=
    fun s => (kp_ssIdx_nonempty (m + 1) _ (kp_nuOf_antitone _ (kp_lamAt_antitone lam0 hdom s))).to_subtype
  unfold dimV
  rw [hV, ← hsp, finrank_span_eq_card hli]
  exact Fintype.card_pos
end Formalism.MainNotions.G.LatticeSystems
