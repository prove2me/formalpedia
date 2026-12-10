-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.symG_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:14.103398+00:00
-- url     : https://prove2.me/submissions/ad5d761a-e804-46e0-b9a9-1c7169fd01eb

import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Theorems.hex_ba.hex_ac.Thm_Formalism_MainNotions_TestSideWords_symG_zero
import Theorems.hex_e4.hex_0d.Thm_Formalism_MainNotions_TestSideWords_symG_add
import Theorems.hex_1f.hex_b8.Thm_Formalism_MainNotions_TestSideWords_symG_smul
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
variable (p : ℕ) {n' m r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) (F : Frames n' r)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (Q : Submodule (KK O) (MvPolynomial (TV n' (m + 1)) (KK O))) (Sj : ℤ → Set (SegRing O r K))
    (l : Fin n' × Fin (r + K) →₀ ℕ) (ga : TV n' (m + 1) →₀ ℕ)
    (h : ∀ x : ℤ → SegRing O r K, (∀ j : ℕ, j < F.J → x j ∈ Sj j) → symG p O hk F l ga x ∈ Q) :
    ∀ x : ℤ → SegRing O r K, (∀ j : ℕ, j < F.J → x j ∈ Submodule.span O (Sj j)) → symG p O hk F l ga x ∈ Q := by
  have key : ∀ k : ℕ, ∀ x : ℤ → SegRing O r K,
      (∀ j : ℕ, j < F.J → (j < k → x j ∈ Submodule.span O (Sj j)) ∧ (k ≤ j → x j ∈ Sj j)) →
        symG p O hk F l ga x ∈ Q := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact h x (fun j hj => (hx j hj).2 (Nat.zero_le j))
    | succ k ih =>
      intro x hx
      by_cases hkJ : k < F.J
      · have hk' : k ∈ Finset.range F.J := Finset.mem_range.2 hkJ
        have hspan : ∀ y ∈ Submodule.span O (Sj k),
            symG p O hk F l ga (Function.update x (k : ℤ) y) ∈ Q := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hyS =>
            apply ih
            intro j hj
            by_cases hjk : j = k
            · rw [hjk, Function.update_self]
              exact ⟨fun h' => absurd h' (lt_irrefl _), fun _ => hyS⟩
            · have hne : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast hjk
              rw [Function.update_of_ne hne]
              exact ⟨fun h' => (hx j hj).1 (by omega), fun h' => (hx j hj).2 (by omega)⟩
          | zero =>
            rw [symG_zero p O hk F l ga x k hk']
            exact Q.zero_mem
          | add a b _ _ ha hb =>
            rw [symG_add p O hk F l ga x k hk']
            exact Q.add_mem ha hb
          | smul c a _ ha =>
            rw [symG_smul p O hk F l ga x k hk']
            exact Q.smul_mem _ ha
        have h1 := hspan (x k) ((hx k hkJ).1 (Nat.lt_succ_self k))
        rwa [Function.update_eq_self] at h1
      · apply ih
        intro j hj
        exact ⟨fun h' => (hx j hj).1 (by omega), fun h' => absurd h' (by omega)⟩
  intro x hx
  exact key F.J x (fun j hj => ⟨fun _ => hx j hj, fun h' => absurd h' (by omega)⟩)
end Formalism.MainNotions.TestSideWords
