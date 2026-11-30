-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.gcd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:25:55.502262+00:00
-- url     : https://prove2.me/submissions/05e19afc-e06a-46af-9ea5-98c6c26e62ed

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
namespace Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
theorem _root_.solution {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) :
    Int.gcd (a : ℤ) (Int.gcd b c : ℤ) = 1 := by
  by_contra hne
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hne
  have hg : (r : ℤ) ∣ (Int.gcd (a : ℤ) (Int.gcd b c : ℤ) : ℤ) := by exact_mod_cast hrg
  have h1 : (r : ℤ) ∣ (a : ℤ) := hg.trans (Int.gcd_dvd_left _ _)
  have h2 : (r : ℤ) ∣ (Int.gcd b c : ℤ) := hg.trans (Int.gcd_dvd_right _ _)
  have h3 : (r : ℤ) ∣ b := h2.trans (Int.gcd_dvd_left _ _)
  have h4 : (r : ℤ) ∣ c := h2.trans (Int.gcd_dvd_right _ _)
  obtain ⟨a', ha'⟩ := h1
  obtain ⟨b', hb'⟩ := h3
  obtain ⟨c', hc'⟩ := h4
  have h0 := hOK.1
  have hdv : ((r * r : ℕ) : ℤ) ∣ (d : ℤ) := by
    refine ⟨4 * a' * c' - b' * b', ?_⟩
    rw [ha', hb', hc'] at h0
    push_cast
    linear_combination (-1 : ℤ) * h0
  have hdv' : r * r ∣ d := by exact_mod_cast hdv
  have hu := (Irreducible.squarefree hOK.2.2.2) r hdv'
  exact hr.one_lt.ne' (Nat.isUnit_iff.mp hu)
end Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas
