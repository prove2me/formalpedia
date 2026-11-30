-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.pow_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:01:29.284081+00:00
-- url     : https://prove2.me/submissions/4aae41ff-ef48-4ae1-9e68-cff036b23f90

import Definitions.hex_13.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_HhZero
import Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
import Theorems.hex_ac.hex_a2.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_ru_tc
import Theorems.hex_2b.hex_d0.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_pow_closed
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv
import Theorems.hex_5b.hex_03.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_zero
import Theorems.hex_ad.hex_c9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PrismSpan
variable {P Q : Type} [Group P] [Group Q]
variable (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g)
include hs hu
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution {a b : ℕ} {z : Bi P Q a (b + 2)} (hz : PInv pr z) (hdz : dv z = 0) :
    ∀ k : ℕ, ∃ E : Bi P Q a (b + 1), PInv pr E ∧
      ((RuL (P := P) u a (b + 2)) ^ k) z - ((TcL (s u) a (b + 2)) ^ k) z = dv E := by
  have htr : ∀ (n : ℕ) (G : (Fin (n + 1) → P) → ℝ) (g : P) (y : Fin n → P),
      prism (fun p => p * (s u)⁻¹) G (fun j => g * y j) =
        prism (fun p => p * (s u)⁻¹) (fun v => G (fun j => g * v j)) y := by
    intro n
    induction n with
    | zero => intro G g y; rfl
    | succ n ih =>
      intro G g y
      rw [prism_succ, prism_succ]
      have e1 : (Fin.cons (g * y 0) (fun i => g * y i * (s u)⁻¹) : Fin (n + 2) → P) =
          fun j => g * (Fin.cons (y 0) (fun i => y i * (s u)⁻¹) : Fin (n + 2) → P) j := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [mul_assoc]
      have e2 : ∀ v : Fin (n + 1) → P, (Fin.cons (g * y 0) (fun j => g * v j) : Fin (n + 2) → P) =
          fun j => g * (Fin.cons (y 0) v : Fin (n + 2) → P) j := by
        intro v
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp
      have ih' := ih (fun w => G (Fin.cons (g * y 0) w)) g (Fin.tail y)
      simp only [e2] at ih'
      simp only [e1]
      congr 1
  have hg : ∀ g : P, pr ((s u)⁻¹ * g * s u) = pr g := by
    intro g
    rw [map_mul, map_mul, map_inv, hs, mul_assoc, hu (pr g), ← mul_assoc, inv_mul_cancel, one_mul]
  have hTcP : ∀ {c : ℕ} (F : Bi P Q a c), PInv pr F → PInv pr (Tc (s u) F) := by
    intro c F hF g x y
    have h := hF ((s u)⁻¹ * g * s u) x (fun j => (s u)⁻¹ * y j * s u)
    rw [hg] at h
    change F (fun i => pr g * x i) (fun j => (s u)⁻¹ * (g * y j) * s u) = F x (fun j => (s u)⁻¹ * y j * s u)
    rw [← h]
    congr 1
    funext j
    group
  have hHvP : ∀ {c : ℕ} (F : Bi P Q a (c + 1)), PInv pr F → PInv pr (Hv (s u)⁻¹ F) := by
    intro c F hF g x y
    change prism (fun p => p * (s u)⁻¹) (F (fun i => pr g * x i)) (fun j => g * y j) =
      prism (fun p => p * (s u)⁻¹) (F x) y
    rw [htr]
    congr 1
    funext v
    exact hF g x v
  have hdvadd : ∀ A B : Bi P Q a (b + 1), dv (A + B) = dv A + dv B := by
    intro A B
    funext x y
    simp [dv, dc, Finset.sum_add_distrib, mul_add]
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun g x y => rfl, ?_⟩
    funext x y
    simp [dv, dc]
  | succ k ih =>
    obtain ⟨E, hE, hEq⟩ := ih
    obtain ⟨hw1, hw2⟩ := pow_closed pr s hs u hu hz hdz k
    refine ⟨Tc (s u) (Hv (s u)⁻¹ (((RuL (P := P) u a (b + 2)) ^ k) z)) + Tc (s u) E, ?_, ?_⟩
    · intro g x y
      simp only [Pi.add_apply]
      rw [hTcP _ (hHvP _ hw1) g x y, hTcP _ hE g x y]
    · have h1 := ru_tc pr s hs u hu hw1 hw2
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      generalize ((RuL (P := P) u a (b + 2)) ^ k) z = w at hEq h1 hw1 hw2 ⊢
      generalize ((TcL (s u) a (b + 2)) ^ k) z = T at hEq ⊢
      have hsplit : RuL (P := P) u a (b + 2) w - TcL (s u) a (b + 2) T =
          (RuL (P := P) u a (b + 2) w - TcL (s u) a (b + 2) w) + TcL (s u) a (b + 2) (w - T) := by
        rw [map_sub]
        abel
      rw [hsplit, hEq, hdvadd]
      change (Ru u w - Tc (s u) w) + Tc (s u) (dv E) = _
      rw [h1]
      rfl
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
