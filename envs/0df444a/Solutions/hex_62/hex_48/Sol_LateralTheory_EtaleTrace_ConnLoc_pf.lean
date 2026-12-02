-- Prove2me | solution 1 for LateralTheory.EtaleTrace.ConnLoc_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:41:57.088267+00:00
-- url     : https://prove2.me/submissions/eabd2add-05bb-4526-92a0-7e2b5f732cc9

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution : ConnLoc := by
  intro X hX P Q hPs hQs hE hD hL
  obtain ⟨Sv, hSv, hSs⟩ := hL
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hSv
  have hi : ∀ i, P (𝒰.X i) (𝒰.f i) ∨ Q (𝒰.X i) (𝒰.f i) := fun i => hSs _ _ (h𝒰 _ _ (Presieve.ofArrows.mk i))
  have hcov := ((Scheme.presieve₀_mem_precoverage_iff _).mp 𝒰.mem₀).1
  have hop : ∀ i, IsOpen (Set.range (𝒰.f i)) := fun i => by
    haveI : Etale (𝒰.f i) := 𝒰.map_prop i
    exact (𝒰.f i).isOpenMap.isOpen_range
  let A : Set X := ⋃ (i) (_ : P (𝒰.X i) (𝒰.f i)), Set.range (𝒰.f i)
  let B : Set X := ⋃ (i) (_ : ¬ P (𝒰.X i) (𝒰.f i)), Set.range (𝒰.f i)
  have hAo : IsOpen A := isOpen_iUnion fun i => isOpen_iUnion fun _ => hop i
  have hBo : IsOpen B := isOpen_iUnion fun i => isOpen_iUnion fun _ => hop i
  have hAB : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    obtain ⟨i, hx⟩ := hcov x
    by_cases h : P (𝒰.X i) (𝒰.f i)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨i, h, hx⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨i, h, hx⟩)
  have hdis : ∀ x, x ∈ A → x ∈ B → False := by
    intro x hA hB
    obtain ⟨i, hPi, a, ha⟩ := Set.mem_iUnion₂.1 hA
    obtain ⟨j, hPj, b, hb⟩ := Set.mem_iUnion₂.1 hB
    have hQj : Q (𝒰.X j) (𝒰.f j) := (hi j).resolve_left hPj
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := 𝒰.f i) (g := 𝒰.f j) a b (ha.trans hb.symm)
    have h1 := hPs _ _ _ (pullback.fst (𝒰.f i) (𝒰.f j)) hPi
    have h2 := hQs _ _ _ (pullback.snd (𝒰.f i) (𝒰.f j)) hQj
    rw [← pullback.condition] at h2
    exact (hD _ _ h1 h2).false z
  have hAc : IsClosed A := by
    have : A = Bᶜ := by
      ext x; constructor
      · intro hA hB; exact hdis x hA hB
      · intro hB; exact (hAB x).resolve_right hB
    rw [this]; exact hBo.isClosed_compl
  have hmem := Scheme.Cover.mem_grothendieckTopology 𝒰
  rcases isClopen_iff.1 ⟨hAc, hAo⟩ with h0 | h1
  · right
    refine ⟨_, hmem, fun V g hg => ?_⟩
    obtain ⟨W, h, g', ⟨i⟩, rfl⟩ := hg
    apply hQs
    by_cases hP : P (𝒰.X i) (𝒰.f i)
    · refine (hE _ _ ⟨fun a => ?_⟩).2
      have : 𝒰.f i a ∈ A := Set.mem_iUnion₂.2 ⟨i, hP, a, rfl⟩
      rw [h0] at this; exact this
    · exact (hi i).resolve_left hP
  · left
    refine ⟨_, hmem, fun V g hg => ?_⟩
    obtain ⟨W, h, g', ⟨i⟩, rfl⟩ := hg
    apply hPs
    by_cases hP : P (𝒰.X i) (𝒰.f i)
    · exact hP
    · refine (hE _ _ ⟨fun a => ?_⟩).1
      have hb : 𝒰.f i a ∈ B := Set.mem_iUnion₂.2 ⟨i, hP, a, rfl⟩
      have ha : 𝒰.f i a ∈ A := by rw [h1]; trivial
      exact hdis _ ha hb
end LateralTheory.EtaleTrace
