-- Prove2me | solution 1 for IDPDilation.proposition_22_theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:09.319024+00:00
-- url     : https://prove2.me/submissions/0be368ff-bc96-4345-acb0-0df7249fd8e4

import Theorems.hex_da.hex_38.Thm_IDPDilation_proposition_7_necessity
import Theorems.hex_04.hex_a4.Thm_IDPDilation_lcm_dvd_dilation_general

open FourBlockIP.FPT

theorem solution (m Δ M : ℕ) (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) (hM : 0 < M)
    (h : ∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ) :
    (Finset.Icc 1 (Δ ^ m - 1)).lcm id ∣ M := by
  let cls : MatrixClass := {S | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)}
  have hidp : IDPAfterDilation cls M := by
    apply IDPDilation.proposition_7_necessity cls M hM
    rintro m' n A ⟨hm', hA⟩ f r L _
    simp only at hm'
    subst hm'
    obtain ⟨F, hFc, hFeq⟩ := h A hA f r
    exact ⟨F, hFc, fun z _ => hFeq z (Set.mem_univ z)⟩
  exact IDPDilation.lcm_dvd_dilation_general cls M m Δ hΔ hm
    (fun n A hA => ⟨rfl, hA⟩) hidp
