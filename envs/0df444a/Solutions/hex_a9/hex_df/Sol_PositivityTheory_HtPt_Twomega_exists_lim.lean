-- Prove2me | solution 1 for PositivityTheory.HtPt.Twomega.exists_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:26.96352+00:00
-- url     : https://prove2.me/submissions/46a2d79f-ee9a-453b-a5b5-c0fd87258f5f

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega
import Theorems.hex_2c.hex_27.Thm_PositivityTheory_HtPt_Twomega_cong_iff
import Theorems.hex_c4.hex_ab.Thm_PositivityTheory_HtPt_Twomega_smod_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
variable {p : ℕ} {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
namespace PositivityTheory.HtPt.Twomega
theorem _root_.solution [Module.Free O M] [Module.Finite O M] (hO : IsAdicComplete (Ideal.span {(p : O)}) O)
    (w : ℕ → M) (h : ∀ n, ∃ u : M, w (n + 1) = w n + (p ^ n) • u) :
    ∃ W : M, ∀ n, ∃ u : M, W = w n + (p ^ n) • u := by
  let b := Module.Free.chooseBasis O M
  have key : ∀ i, ∃ c : O, ∀ n, (p : O) ^ n ∣ c - b.equivFun (w n) i := by
    intro i
    have h1 : ∀ n, b.equivFun (w n) i ≡ b.equivFun (w (n + 1)) i
        [SMOD (Ideal.span {(p : O)} ^ n • ⊤ : Submodule O O)] :=
      fun n => (smod_iff n _ _).2 ((cong_iff b n _ _).1 (h n) i)
    obtain ⟨c, hc⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : O)}) (fun n => b.equivFun (w n) i)
      fun {m n} hmn => by
        induction n, hmn using Nat.le_induction with
        | base => rfl
        | succ n hmn ih =>
          exact ih.trans ((h1 n).mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)))
    exact ⟨c, fun n => (smod_iff n _ _).1 (hc n)⟩
  choose c hc using key
  exact ⟨b.equivFun.symm c, fun n => (cong_iff b n _ _).2 fun i => by
    rw [LinearEquiv.apply_symm_apply]; exact hc i n⟩
end PositivityTheory.HtPt.Twomega
