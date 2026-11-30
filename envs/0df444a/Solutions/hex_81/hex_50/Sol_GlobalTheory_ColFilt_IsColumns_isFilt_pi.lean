-- Prove2me | solution 1 for GlobalTheory.ColFilt.IsColumns.isFilt_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:25.921513+00:00
-- url     : https://prove2.me/submissions/a866f36f-04c0-4a4d-b3a8-8c6af446a31b

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_39.hex_8e.Thm_GlobalTheory_ColFilt_IsColumns_isFilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
namespace GlobalTheory.ColFilt
namespace IsColumns
theorem _root_.solution (hK : IsColumns K Col ι) [Finite J] [∀ j, (Ij j).IsStrictlyGE 0] :
    IsFilt (dPi K Ij e) (fun p => dPi (Col p) Ij e) (vanPi ι Ij e) (restrPi ι Ij e) where
  dd n m k x := funext fun _ => δ_δ _ _ _ _
  dF p n m h α hα j hj := (hK.isFilt (Ij j)).dF p _ _ (by omega) _ (hα j hj)
  rd p n m n' m' hn hm h α hα := funext fun j =>
    (hK.isFilt (Ij j)).rd p _ _ _ _ (by omega) (by omega) (by omega) _ (hα j trivial)
  mono p q n hpq α hα j hj := (hK.isFilt (Ij j)).mono p q _ hpq (hα j hj)
  ker p n m h α hα :=
    ⟨fun h0 j hj => ((hK.isFilt (Ij j)).ker p _ (m - e j) (by omega) _ (hα j hj)).1 (congrFun h0 j),
      fun h0 => funext fun j => ((hK.isFilt (Ij j)).ker p _ (m - e j) (by omega) _ (hα j trivial)).2 (h0 j trivial)⟩
  surj p n m h y := by
    choose x hx hx' using fun j => (hK.isFilt (Ij j)).surj p (n - e j) (m - e j) (by omega) (y j)
    exact ⟨x, fun j _ => hx j, funext hx'⟩
  top n α j _ := (hK.isFilt (Ij j)).top _ _
  bot n := by
    choose N hN using fun j => (hK.isFilt (Ij j)).bot (n - e j)
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddBelow
    exact ⟨M, fun α hα => funext fun j =>
      hN j _ ((hK.isFilt (Ij j)).mono _ _ _ (hM ⟨j, rfl⟩) (hα j trivial))⟩
end IsColumns
end GlobalTheory.ColFilt
