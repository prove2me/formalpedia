-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveMV.van_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:01.329132+00:00
-- url     : https://prove2.me/submissions/ebb980df-a364-4613-b482-f8c24389d226

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Theorems.hex_76.hex_8c.Thm_GlobalTheory_CompanionTheory_CosieveMV_face_start
import Theorems.hex_f2.hex_00.Thm_GlobalTheory_CompanionTheory_CosieveMV_d_congr
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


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
noncomputable section
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveMV
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
variable {F}
namespace GlobalTheory.CompanionTheory.CosieveMV
theorem _root_.solution {U V : ObjectProperty C} (hU : Cosieve U) (hV : Cosieve V) {j : ℕ}
    (h1 : Van F U j) (h2 : Van F V j) (h3 : ∀ i, j = i + 1 → Van F (fun T => U T ∧ V T) i) :
    Van F (fun T => U T ∨ V T) j := by
  intro x hx
  have ca := h1 x fun s h => hx s (Or.inl h)
  have cb := h2 x fun s h => hx s (Or.inr h)
  cases j with
  | zero =>
    rintro s (h | h)
    · exact ca s h
    · exact cb s h
  | succ n =>
    obtain ⟨a, ha⟩ := ca
    obtain ⟨b, hb⟩ := cb
    have hz : ∀ s : ComposableArrows C (n + 1), (U (s.obj 0) ∧ V (s.obj 0)) →
        CrystallineSemistableComparison.CH.d F n (a - b) s = 0 := by
      intro s hs
      rw [map_sub, Pi.sub_apply, ← ha s hs.1, ← hb s hs.2, sub_self]
    have hc := h3 n rfl (a - b) hz
    obtain ⟨a', ha', hab⟩ : ∃ a' : CrystallineSemistableComparison.CH.Cn F n,
        (∀ s : ComposableArrows C (n + 1), U (s.obj 0) → x s = CrystallineSemistableComparison.CH.d F n a' s) ∧
        ∀ s : ComposableArrows C n, U (s.obj 0) → V (s.obj 0) → a' s = b s := by
      cases n with
      | zero => exact ⟨a, ha, fun s h h' => sub_eq_zero.1 (hc s ⟨h, h'⟩)⟩
      | succ m =>
        obtain ⟨c, hc⟩ := hc
        refine ⟨a - CrystallineSemistableComparison.CH.d F m c, fun s h => ?_, fun s h h' => ?_⟩
        · rw [map_sub, CrystallineSemistableComparison.CH.d_d, sub_zero]
          exact ha s h
        · have e := hc s ⟨h, h'⟩
          rw [Pi.sub_apply] at e ⊢
          rw [← e]
          abel
    classical
    refine ⟨fun s => if U (s.obj 0) then a' s else b s, fun s hs => ?_⟩
    by_cases hu : U (s.obj 0)
    · rw [ha' s hu]
      exact d_congr _ _ s fun i => (if_pos (face_start hU i s hu)).symm
    · have hv : V (s.obj 0) := hs.resolve_left hu
      rw [hb s hv]
      refine d_congr _ _ s fun i => ?_
      by_cases hui : U ((face i s).obj 0)
      · exact (hab _ hui (face_start hV i s hv)).symm.trans (if_pos hui).symm
      · exact (if_neg hui).symm
end GlobalTheory.CompanionTheory.CosieveMV
