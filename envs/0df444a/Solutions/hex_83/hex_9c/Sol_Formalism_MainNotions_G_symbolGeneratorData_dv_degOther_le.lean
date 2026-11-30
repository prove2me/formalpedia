-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_degOther_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:01.202348+00:00
-- url     : https://prove2.me/submissions/b9031e6e-d3b4-4215-9900-a1df2612ed0b

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_61.hex_36.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_lt
import Theorems.hex_ec.hex_19.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_inj
import Theorems.hex_2a.hex_8e.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_mem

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
variable {O : Type} [CommRing O] {K : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j : ℤ) (i : Fin (Mj F j)) (A : Fin r → Fin (Mj F j))
    (hA : ∀ l : Fin r, eL F j (A l) = Arow F (eL F j i) l.val) (d' : Fin (Mj F j) → ℕ) (dd : ℤ → ℕ)
    (hdd : ∀ a, d' a ≤ dd (eL F j a)) :
    otherVectorDegree (LLs F j).toLetters {y | y < i} A d' ≤
      ∑ y ∈ (F.letters j).filter (fun y => Even y ∧ y < eL F j i ∧ ∀ l < r, y ≠ Arow F (eL F j i) l), dd y := by
  unfold otherVectorDegree
  calc _ ≤ ∑ a : Fin (Mj F j), (if a ∈ {y | y < i} ∧ (LLs F j).toLetters.vec a = true ∧ a ∉ Set.range A
        then dd (eL F j a) else 0) := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs
        · exact hdd a
        · exact le_rfl
    _ = ∑ a ∈ univ.filter (fun a : Fin (Mj F j) => a ∈ {y | y < i} ∧ (LLs F j).toLetters.vec a = true ∧
          a ∉ Set.range A), dd (eL F j a) := by rw [Finset.sum_filter]
    _ = ∑ y ∈ (univ.filter (fun a : Fin (Mj F j) => a ∈ {y | y < i} ∧ (LLs F j).toLetters.vec a = true ∧
          a ∉ Set.range A)).image (eL F j), dd y := by
        rw [Finset.sum_image (fun a _ b _ h => dv_eL_inj F j h)]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 ha
        refine Finset.mem_filter.2 ⟨dv_eL_mem F j a, ?_, (dv_eL_lt F j a i).2 h1, ?_⟩
        · exact of_decide_eq_true h2
        · intro l hl he
          apply h3
          exact ⟨⟨l, hl⟩, dv_eL_inj F j (by rw [hA ⟨l, hl⟩]; exact he.symm)⟩
end Formalism.MainNotions.G.symbolGeneratorData
