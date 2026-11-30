-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.pr_polyAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:11:46.437586+00:00
-- url     : https://prove2.me/submissions/b24816a0-5386-4f99-a05f-8e331adf88b2

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_b2.hex_4b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (R : LevelModel S LL Ks Δ D) (s : ℕ) (hs : s < ell) (P : Polynomial O) (e : S.Lv) :
    R.pr s (E.polyAct P (S.gE s) e) =
      (R.lev s).pAct (P.map (algebraMap O LL)) (R.pr s e) := by
  unfold E.polyAct Level.pAct
  rw [Polynomial.sum_over_range' P (fun k => by simp) (P.natDegree + 1) (Nat.lt_succ_self _),
    Polynomial.sum_over_range' (P.map (algebraMap O LL)) (fun k => by simp) (P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [R.pr_smul, R.ρ_C, pr_iter R s hs, Polynomial.coeff_map, HahnSeries.ofPowerSeries_C]
  exact HahnModule.single_zero_smul_eq_smul ℤ
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
