-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.liftingProperty_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:34:44.625758+00:00
-- url     : https://prove2.me/submissions/335e1540-045b-4fba-8ad0-3fe2698051e9

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_c9.hex_a4.Thm_GlobalTheory_CompanionTheory_LiftLat_afg_of_bij
import Theorems.hex_b5.hex_fb.Thm_GlobalTheory_CompanionTheory_LiftLat_top_part
import Theorems.hex_e3.hex_81.Thm_GlobalTheory_CompanionTheory_LiftLat_quo_part
import Theorems.hex_1c.hex_7d.Thm_GlobalTheory_CompanionTheory_LiftLat_bij_quoM
import Theorems.hex_30.hex_28.Thm_GlobalTheory_CompanionTheory_LiftLat_sub_HQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution (c : b.R) (s : ℕ) (hzero : ∀ T : Q.FullSubcategory, (sFil Q (s : ℤ)).S T = ⊥)
    (htf : ∀ (r : ℤ) (T : Q.FullSubcategory) (x : (sP Q).A.obj T), c • x ∈ (sFil Q r).S T → x ∈ (sFil Q r).S T)
    (hQ : ∀ t : ℕ, t ≤ s → ∀ j, AFG c (HQ Q 0 t j))
    (hb : ∀ (M M' : Type 1) [AddCommGroup M] [Module b.R M] [AddCommGroup M'] [Module b.R M'], AFG c M → AFG c M' →
      ∃ k : ℕ, (∀ (x : M') (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0) ∧
      (∀ x : M, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0) ∧
      ∀ x : ℕ → M, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) → ∃ z : M, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y) (j : ℕ) :
    ∃ e : ℕ, LiftP Q c s j e := by
  have htop : ∀ (T : Q.FullSubcategory) (x : (sP Q).A.obj T), c • x = 0 → x = 0 := fun T x h => by
    have h' : x ∈ (sFil Q (s : ℤ)).S T := htf _ T x (by rw [h]; exact Ideal.zero_mem _)
    rw [hzero] at h'
    exact h'
  have hHO : ∀ j, AFG c (HO Q j) := fun j =>
    afg_of_bij _ (quoM Q s j) (bij_quoM Q _ hzero j) (hQ s le_rfl j)
  obtain ⟨k, a, b, d⟩ := hb _ _ (hHO j) (hHO (j + 1))
  obtain ⟨p1, p2⟩ := top_part Q c htop j k a b d
  have hr : ∀ t : ℕ, ∃ e : ℕ, t ≤ s → ∀ z : HO Q j,
      (∀ n, redM Q (some (t : ℤ)) (c ^ n) j z = 0) → c ^ e • quoM Q t j z = 0 := by
    intro t
    by_cases ht : t ≤ s
    · obtain ⟨e, a, b, d⟩ := hb _ _ (hQ t ht j) (hQ t ht (j + 1))
      exact ⟨e, fun _ z hz => quo_part Q c t (htf t) j e a b d z hz⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose f hf using hr
  refine ⟨2 * k + (Finset.range (s + 1)).sup f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := p1 x hx
    refine ⟨c ^ (Finset.range (s + 1)).sup f • z, fun n => ?_⟩
    rw [map_smul, hz, smul_smul, ← pow_add, Nat.add_comm ((Finset.range (s + 1)).sup f)]
  · intro z hz
    rw [show 2 * k + (Finset.range (s + 1)).sup f = (k + (Finset.range (s + 1)).sup f) + k by omega, pow_add, mul_smul,
      p2 z hz, smul_zero]
  · intro r hrs z hz
    by_cases h0 : r ≤ 0
    · have : Subsingleton (HQ Q 0 r j) := sub_HQ Q r h0 j
      exact Subsingleton.elim _ _
    · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r)
      have ht : t ≤ s := by omega
      have hle : f t ≤ (Finset.range (s + 1)).sup f := Finset.le_sup (Finset.mem_range.2 (by omega))
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
      rw [hu, show 2 * k + (f t + u) = (2 * k + u) + f t by omega, pow_add, mul_smul, hf t ht z hz, smul_zero]
end GlobalTheory.CompanionTheory.LiftLat
