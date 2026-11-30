-- Prove2me | solution 1 for SheetDecomposition.rigid_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:18.848959+00:00
-- url     : https://prove2.me/submissions/909e291c-0b77-42cd-a548-0bff0e82c04f

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace SheetDecomposition
theorem _root_.solution {Λ : Type} [AddCommGroup Λ] (B : Λ →+ Λ →+ ℝ) (pos : ∀ v, v ≠ 0 → 0 < B v v)
    (fin : ∀ C : ℝ, {v | B v v ≤ C}.Finite) (γ : Λ →+ Λ) (iso : ∀ x y, B (γ x) (γ y) = B x y) (M : ℕ) (hM : 3 ≤ M)
    (hγ : ∀ v, ∃ e, γ v = v + M • e) (v : Λ) : γ v = v := by
  by_contra hv
  have nn : ∀ v, 0 ≤ B v v := fun v => by
    by_cases h : v = 0
    · simp [h]
    · exact (pos v h).le
  let W : Set Λ := {z | z ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ x, k • z = γ x - x}
  have h1 : γ v - v ∈ W := ⟨sub_ne_zero.2 hv, 1, one_pos, v, one_smul _ _⟩
  obtain ⟨z, ⟨⟨hz0, k, hk, x, hx⟩, hzC⟩, hmin⟩ := Set.exists_min_image
    (W ∩ {w | B w w ≤ B (γ v - v) (γ v - v)}) (fun w => B w w) ((fin _).inter_of_right _) ⟨_, h1, Set.mem_setOf_eq ▸ le_refl _⟩
  obtain ⟨e, he⟩ := hγ z
  have he' : M • e = γ z - z := by rw [he]; abel
  have hz := pos z hz0
  have hb : (M : ℝ) * (M * B e e) + B (γ z + z) (γ z + z) = 4 * B z z := by
    have : B (M • e) (M • e) = (M : ℝ) * (M * B e e) := by
      simp only [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    rw [← this, he']
    simp only [map_sub, map_add, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, iso]
    ring
  have hM' : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hlt : B e e < B z z := by
    have a1 := nn e
    have a2 := nn (γ z + z)
    have a3 : 9 * B e e ≤ (M : ℝ) * (M * B e e) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) a1
    linarith
  have e0 : e = 0 := by
    by_contra e0
    have := hmin e ⟨⟨e0, M, by omega, z, he'⟩, hlt.le.trans hzC⟩
    exact absurd hlt (not_lt.2 this)
  have hfix : γ z = z := by simpa [e0] using he
  have h0 : (k : ℝ) * B z z = 0 := by
    have : B (k • z) z = (k : ℝ) * B z z := by simp only [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    rw [← this, hx, map_sub, AddMonoidHom.sub_apply, ← iso x z, hfix, sub_self]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  exact absurd h0 (mul_pos this hz).ne'
end SheetDecomposition
