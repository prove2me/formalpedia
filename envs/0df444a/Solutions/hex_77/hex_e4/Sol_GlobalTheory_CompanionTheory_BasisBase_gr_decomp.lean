-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasisBase.gr_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:37:33.464159+00:00
-- url     : https://prove2.me/submissions/a1e14905-21e7-45e5-906d-e401b2fb022f

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'
namespace GlobalTheory.CompanionTheory.BasisBase
theorem _root_.solution {K B : Type} [CommRing K] [CommRing B] [Algebra K B] {I : Ideal B} (γ : DividedPowers I) (m : ℕ)
    (S : GrSplit K γ m) :
    (∀ b : B, ∃ n : ∀ i, S.N i, b = ∑ i, S.ν i (n i)) ∧ ∀ n : ∀ i, S.N i, ∑ i, S.ν i (n i) = 0 → n = 0 := by
  have anti : ∀ {a b : ℕ}, a ≤ b → pdP γ b ≤ pdP γ a := fun h =>
    Ideal.span_mono fun _ ⟨l, hl, hr, hz⟩ => ⟨l, hl, h.trans hr, hz⟩
  constructor
  · have key : ∀ d, d ≤ m → ∀ x ∈ pdP γ (m - d), ∃ n : ∀ i, S.N i, x = ∑ i, S.ν i (n i) := by
      intro d
      induction d with
      | zero =>
        intro _ x hx
        rw [Nat.sub_zero, S.nil] at hx
        exact ⟨0, by simpa using Ideal.mem_bot.1 hx⟩
      | succ d ih =>
        intro hd x hx
        let i0 : Fin m := ⟨m - (d + 1), by omega⟩
        obtain ⟨n0, hn0⟩ := S.surj i0 x hx
        have e : (i0 : ℕ) + 1 = m - d := by simp only [i0]; omega
        rw [e] at hn0
        obtain ⟨n, hn⟩ := ih (by omega) _ hn0
        refine ⟨n + Pi.single i0 n0, ?_⟩
        have h1 : ∑ i, S.ν i ((Pi.single i0 n0 : ∀ i, S.N i) i) = S.ν i0 n0 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro b _ hb
            simp [Pi.single_eq_of_ne hb]
          · simp
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, h1, ← hn]
        ring
    intro b
    refine key m le_rfl b ?_
    have : pdP γ (m - m) = ⊤ := by
      rw [Nat.sub_self, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
    rw [this]; trivial
  · intro n hn
    have key : ∀ k, ∀ i : Fin m, (i : ℕ) < k → n i = 0 := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact ih i h
        · have h2 : S.ν i (n i) = - ∑ b ∈ Finset.univ.erase i, S.ν b (n b) := by
            rw [eq_neg_iff_add_eq_zero, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
            exact hn
          refine S.inj i _ ?_
          rw [h2]
          refine Ideal.neg_mem_iff _ |>.2 (Ideal.sum_mem _ fun b hb => ?_)
          have hbi : b ≠ i := Finset.ne_of_mem_erase hb
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbi) with h3 | h3
          · rw [ih b (by omega), map_zero]
            exact Ideal.zero_mem _
          · exact anti (by omega) (S.mem b _)
    funext i
    exact key _ i (Nat.lt_succ_self _)
end GlobalTheory.CompanionTheory.BasisBase
