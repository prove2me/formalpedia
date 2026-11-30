-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.multi_swap_last_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:10:53.562724+00:00
-- url     : https://prove2.me/submissions/e3263c29-8ac0-4e2a-a13c-9923784c741b

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
import Theorems.hex_5a.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_symm_last_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : IFamily F ι} (hI : IsFieldIntersection I)
    {V : Ideal (MRingOver F ι)} {m : ℕ} (hV : IsProjVarF V (m + 1 + 1))
    (L : Fin (m + 1 + 1) → K → ℤ) :
    I V (m + 1 + 1) (L ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) =
      I V (m + 1 + 1) L := by
  have hL : L = Fin.snoc (α := fun _ => K → ℤ)
      (Fin.snoc (α := fun _ => K → ℤ) (Fin.init (Fin.init L)) (L (Fin.last m).castSucc)) (L (Fin.last (m + 1))) := by
    funext t
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp
    · refine Fin.lastCases ?_ (fun t => ?_) t
      · simp
      · simp [Fin.init]
  have hL' : L ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) = Fin.snoc (α := fun _ => K → ℤ)
      (Fin.snoc (α := fun _ => K → ℤ) (Fin.init (Fin.init L)) (L (Fin.last (m + 1)))) (L (Fin.last m).castSucc) := by
    funext t
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp [Equiv.swap_apply_right]
    · refine Fin.lastCases ?_ (fun t => ?_) t
      · simp [Equiv.swap_apply_left]
      · have h1 : t.castSucc.castSucc ≠ (Fin.last m).castSucc := by
          intro h; exact (Fin.castSucc_lt_last t).ne (Fin.castSucc_injective _ h)
        have h2 : t.castSucc.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.init]
  rw [hL', symm_last_two hI hV, ← hL]
end ReciprocityTheory.ChartRestriction.G.AI.I1
