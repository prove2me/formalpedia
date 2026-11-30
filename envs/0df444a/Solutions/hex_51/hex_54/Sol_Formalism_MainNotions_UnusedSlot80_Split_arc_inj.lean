-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split.arc_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:11.3761+00:00
-- url     : https://prove2.me/submissions/c401aaf5-2370-4c3f-b00d-3b03a05f70e2

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split
theorem _root_.solution (A : ArcP n) (hA : A.OK) {c₁ c₂ : ZMod n} (h₁ : c₁ ∈ A.cuts) (h₂ : c₂ ∈ A.cuts)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < A.len c₁) (hk₂ : k₂ < A.len c₂)
    (h : c₁ - ((A.len c₁ : ℕ) : ZMod n) + (k₁ : ZMod n) = c₂ - ((A.len c₂ : ℕ) : ZMod n) + (k₂ : ZMod n)) :
    c₁ = c₂ ∧ k₁ = k₂ := by
  have hcut := hA.2.2.1
  have key : ∀ {c₁ c₂ : ZMod n} {k₁ k₂ : ℕ}, c₁ ∈ A.cuts → c₂ ∈ A.cuts → k₁ < A.len c₁ → k₂ < A.len c₂ →
      k₁ ≤ k₂ → c₁ - ((A.len c₁ : ℕ) : ZMod n) + (k₁ : ZMod n) = c₂ - ((A.len c₂ : ℕ) : ZMod n) + (k₂ : ZMod n) →
      k₁ = k₂ := by
    intro c₁ c₂ k₁ k₂ h₁ h₂ hk₁ hk₂ hle h
    by_contra hne
    have hlt : k₁ < k₂ := lt_of_le_of_ne hle hne
    have ha : c₁ - ((A.len c₁ : ℕ) : ZMod n) = c₂ - ((A.len c₂ - k₂ + k₁ : ℕ) : ZMod n) := by
      rw [Nat.cast_add, Nat.cast_sub hk₂.le]
      linear_combination h
    exact (hcut c₂ h₂).2.2.2 (A.len c₂ - k₂ + k₁) (by omega) (by omega) (ha ▸ (hcut c₁ h₁).2.2.1)
  have hk : k₁ = k₂ := by
    rcases le_total k₁ k₂ with hle | hle
    · exact key h₁ h₂ hk₁ hk₂ hle h
    · exact (key h₂ h₁ hk₂ hk₁ hle h.symm).symm
  subst hk
  refine ⟨?_, rfl⟩
  have h' : c₁ - ((A.len c₁ : ℕ) : ZMod n) = c₂ - ((A.len c₂ : ℕ) : ZMod n) := add_right_cancel h
  rcases lt_trichotomy (A.len c₁) (A.len c₂) with hl | hl | hl
  · exfalso
    apply (hcut c₂ h₂).2.2.2 (A.len c₂ - A.len c₁) (by omega) (by have := (hcut c₁ h₁).1; omega)
    have e : c₂ - ((A.len c₂ - A.len c₁ : ℕ) : ZMod n) = c₁ := by
      rw [Nat.cast_sub hl.le]
      linear_combination -h'
    rw [e]
    exact h₁
  · rw [hl] at h'
    exact sub_left_injective h'
  · exfalso
    apply (hcut c₁ h₁).2.2.2 (A.len c₁ - A.len c₂) (by omega) (by have := (hcut c₂ h₂).1; omega)
    have e : c₁ - ((A.len c₁ - A.len c₂ : ℕ) : ZMod n) = c₂ := by
      rw [Nat.cast_sub hl.le]
      linear_combination h'
    rw [e]
    exact h₂
end Formalism.MainNotions.UnusedSlot80.Split
