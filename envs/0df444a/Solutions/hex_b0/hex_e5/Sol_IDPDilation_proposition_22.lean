-- Prove2me | solution 1 for IDPDilation.proposition_22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:03:48.711466+00:00
-- url     : https://prove2.me/submissions/dc3bcec4-9ebf-427b-a0f8-28f70347d8c2

import Theorems.hex_ac.hex_6e.Thm_AKS_lcm_lower
import Theorems.hex_04.hex_a4.Thm_IDPDilation_lcm_dvd_dilation_general
import Theorems.hex_a2.hex_b7.Thm_IDPDilation_proposition_22_theorem_1

open FourBlockIP.FPT

lemma p22_fold_dvd (U : ℕ) : ∀ (l : List ℕ) (acc : ℕ), acc ∣ (Finset.Icc 1 U).lcm id →
    (∀ k ∈ l, k + 1 ≤ U) →
    l.foldl (fun acc k => Nat.lcm acc (k + 1)) acc ∣ (Finset.Icc 1 U).lcm id := by
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons a l ih =>
    intro acc h hl
    simp only [List.foldl_cons]
    apply ih
    · apply Nat.lcm_dvd h
      exact Finset.dvd_lcm (s := Finset.Icc 1 U) (f := id)
        (Finset.mem_Icc.mpr ⟨by omega, hl a (by simp)⟩)
    · intro k hk; exact hl k (by simp [hk])

lemma p22_lcmFirst_le (U M : ℕ) (hM : 0 < M) (h : (Finset.Icc 1 U).lcm id ∣ M) :
    AKS.lcmFirst U ≤ M := by
  have h1 : AKS.lcmFirst U ∣ (Finset.Icc 1 U).lcm id := by
    unfold AKS.lcmFirst
    apply p22_fold_dvd U _ 1 (one_dvd _)
    intro k hk; simp at hk; omega
  exact Nat.le_of_dvd hM (h1.trans h)

lemma p22_bound (m Δ M : ℕ) (hU : 8 ≤ Δ ^ m) (hM : 0 < M)
    (h : (Finset.Icc 1 (Δ ^ m - 1)).lcm id ∣ M) : 2 ^ (Δ ^ m - 1) ≤ M :=
  (AKS.lcm_lower (Δ ^ m - 1) (by omega)).trans (p22_lcmFirst_le _ M hM h)

theorem solution (m Δ M : ℕ) (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) (hU : 8 ≤ Δ ^ m) (hM : 0 < M) :
    (IDPAfterDilation {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)} M →
      2 ^ (Δ ^ m - 1) ≤ M) ∧
    ((∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ) →
      2 ^ (Δ ^ m - 1) ≤ M) := by
  refine ⟨fun hidp => p22_bound m Δ M hU hM ?_, fun h => p22_bound m Δ M hU hM ?_⟩
  · exact IDPDilation.lcm_dvd_dilation_general {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)} M m Δ hΔ hm
      (fun n A hA => show _ ∧ _ from ⟨rfl, hA⟩) hidp
  · exact IDPDilation.proposition_22_theorem_1 m Δ M hm hΔ hM h
