-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.numAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:33.715412+00:00
-- url     : https://prove2.me/submissions/2cfe00d0-7eda-4e61-8280-76c166b6ea38

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Theorems.hex_56.hex_80.Thm_Formalism_MainNotions_Proposition5Numerics_le_of_one_le_mul
import Theorems.hex_b2.hex_3e.Thm_Formalism_MainNotions_Proposition5Numerics_card_TL_le
import Theorems.hex_7b.hex_fd.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_seg
import Theorems.hex_e6.hex_fb.Thm_Formalism_MainNotions_Proposition5Numerics_sizes_le
import Theorems.hex_50.hex_72.Thm_Formalism_MainNotions_Proposition5Numerics_slack_bound_joint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p n' m r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r}
  {lam0 : Fin n' → Fin (m + 1) → ℤ} {a Y : ℝ} {cP : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hk : m + 1 = r + K) (hF : FramesOK TT L₁ L₂ N₁ G' F) (hp : 3 ≤ p) (hr : 2 ≤ r) (hL : L₁ ≤ L₂)
    (hnb : NB p m r TT.card a)
    (hfd : ∀ s ∈ TT, a ≤ (flatDeg lam0 s : ℝ) ∧ (flatDeg lam0 s : ℝ) ≤ 2 * a)
    (hcP : 80 * ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) < (cP : ℝ))
    (hII5 : ∀ (Dd : ℕ) (Qj dj B : ℝ), (p : ℝ) ^ Dd ≤ Formalism.CountingSumsFrames.QII p G' → 1 ≤ Qj → Qj ≤ Formalism.CountingSumsFrames.QII p G' →
      dj ≤ 3 * a * (p : ℝ) ^ (-(Dd : ℤ) - L₁ - 1) → a / ((p : ℝ) ^ Dd * Qj) ≤ B →
      r * dj / Qj ≤ 3 * r * (p : ℝ) ^ (-(L₁ : ℤ) - 1) * B ∧
        3 * r * (p : ℝ) ^ (-(L₁ : ℤ) - 1) * B ≤ Formalism.CountingSumsFrames.slII Y (r + K) B / 8)
    (hII0 : ∀ B : ℝ, a / Formalism.CountingSumsFrames.QII p G' ≤ B → 100 * (r : ℝ) ^ 2 * (cP : ℝ) ≤ Formalism.CountingSumsFrames.slII Y (r + K) B) :
    NumAt (K := K) p O F (flatDeg lam0) Y N₁ G' cP (dT TT lam0) 20
      ((TT.card : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a) := by
  have hV := hF.2.1
  have hr1 : 1 ≤ r := by omega
  have ha0 : 0 ≤ a := by linarith [hnb.two_le_a]
  intro J _ Dt dPl dNo ka rho hT hBk
  obtain ⟨hTd, hc, hsl⟩ := hT
  have hJ := hTd.1
  have hnL := hTd.2.1
  have hdd : Dt.d = dPl := hTd.2.2.2.1
  have hnch := hTd.2.2.2.2.2.1
  have hd : ∀ x, (lowP F p x : ℝ) * (Dt.d x : ℝ) ≤ 2 * a := by
    intro x
    have htop : posOf n' (posTL F x) ∈ TT := by
      have := (posTL_seg F hV hr1 hnL x).2.2
      rwa [hF.1] at this
    have e := hBk.2 x
    have e2 : dT TT lam0 (posOf n' (posTL F x)) = flatDeg lam0 (posOf n' (posTL F x)) := by
      unfold dT; rw [if_pos htop]
    rw [e2] at e
    have e3 : lowP F p x * Dt.d x ≤ flatDeg lam0 (posOf n' (posTL F x)) := by
      rw [hdd]
      have := Nat.mul_le_mul_left (lowP F p x) (Nat.le_add_right (dPl x) (dNo x))
      omega
    have e4 : ((lowP F p x * Dt.d x : ℕ) : ℝ) ≤ (flatDeg lam0 (posOf n' (posTL F x)) : ℝ) := by exact_mod_cast e3
    have := (hfd _ htop).2
    push_cast at e4
    linarith
  have hd2 : ∀ x, (Dt.d x : ℝ) ≤ 2 * a := by
    intro x
    have hl : (1 : ℝ) ≤ (lowP F p x : ℝ) := by
      have : 1 ≤ lowP F p x := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    exact le_of_one_le_mul _ _ _ hl (Nat.cast_nonneg _) (hd x)
  have hcard : Fintype.card (TL J Dt.nL r) ≤ TT.card := by
    have := card_TL_le F hV hr1 hJ hnL
    rwa [hF.1] at this
  obtain ⟨s1, s2⟩ := sizes_le Dt TT.card (m + 1) a (by omega) hr1 (by omega) hcard hnch hd2 hnb.two_le_a hnb.p_le
    hnb.fourN hnb.r_le
  refine ⟨?_, ?_, s1, s2⟩
  · refine slack_bound_joint hF hr hp hL (flatDeg lam0) Y (r + K) _ K Dt dPl ka hTd (cP : ℝ) hc (Nat.cast_nonneg _) hsl a ha0 ?_ hd
      hII5 hII0
    intro s hs
    rw [hF.1] at hs
    exact (hfd s hs).1
  · rw [hc]
    linarith
end Formalism.MainNotions.Proposition5Numerics
