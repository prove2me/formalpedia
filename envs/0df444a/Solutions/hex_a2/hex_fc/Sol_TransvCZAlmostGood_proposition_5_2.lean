-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:59:36.943708+00:00
-- url     : https://prove2.me/submissions/664bbd00-342f-4b99-a296-7ed233c49a07

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

open TransvCZAlmostGood
open Classical

namespace A4Cov

variable {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
  [PartialOrder X] [Fintype X] [CellPoset X]

lemma le_iff_sub {Y : Type} [PartialOrder Y] (ρ ρ' : SD Y) : ρ ≤ ρ' ↔ ρ.1 ⊆ ρ'.1 := Iff.rfl

/-- A covering map is injective on every chain. -/
lemma injOn_chain {P : Xt → X} (hP : IsCovering P) (ρ : SD Xt) : Set.InjOn P (ρ.1 : Set Xt) := by
  intro b hb c hc hbc
  obtain ⟨a, ha, htop⟩ := exists_top_of_chain ρ.1 ρ.2.1 ρ.2.2
  have h1 := hP.reflect a b c (htop b hb) (htop c hc) (le_of_eq hbc)
  have h2 := hP.reflect a c b (htop c hc) (htop b hb) (le_of_eq hbc.symm)
  exact le_antisymm h1 h2

/-- Lifts below a fixed cell are unique. -/
lemma lift_eq {P : Xt → X} (hP : IsCovering P) {a b c : Xt} (hb : b ≤ a) (hc : c ≤ a)
    (h : P b = P c) : b = c :=
  le_antisymm (hP.reflect a b c hb hc (le_of_eq h)) (hP.reflect a c b hc hb (le_of_eq h.symm))

/-- The lift below `a` of a cell `w ≤ P a`. -/
noncomputable def liftBelow {P : Xt → X} (hP : IsCovering P) (a : Xt) (w : X) : Xt :=
  if h : w ≤ P a then Classical.choose (hP.lift_below a w h) else a

lemma liftBelow_spec {P : Xt → X} (hP : IsCovering P) (a : Xt) {w : X} (h : w ≤ P a) :
    liftBelow hP a w ≤ a ∧ P (liftBelow hP a w) = w := by
  unfold liftBelow
  rw [dif_pos h]
  exact Classical.choose_spec (hP.lift_below a w h)

lemma liftBelow_le {P : Xt → X} (hP : IsCovering P) (a : Xt) (w : X) :
    liftBelow hP a w ≤ a := by
  by_cases h : w ≤ P a
  · exact (liftBelow_spec hP a h).1
  · unfold liftBelow; rw [dif_neg h]

/-- The lift of a chain of `X` lying below `P a` to a chain below `a`. -/
noncomputable def liftChain {P : Xt → X} (hP : IsCovering P) (a : Xt) (τ : SD X)
    (hτ : ∀ w ∈ τ.1, w ≤ P a) : SD Xt :=
  ⟨τ.1.image (liftBelow hP a), ⟨τ.2.1.image _, by
    intro b hb c hc hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb hc
    obtain ⟨w1, hw1, rfl⟩ := hb
    obtain ⟨w2, hw2, rfl⟩ := hc
    have hne' : w1 ≠ w2 := by intro h; exact hne (by rw [h])
    rcases τ.2.2 hw1 hw2 hne' with h | h
    · left
      apply hP.reflect a _ _ (liftBelow_le hP a w1) (liftBelow_le hP a w2)
      rw [(liftBelow_spec hP a (hτ w1 hw1)).2, (liftBelow_spec hP a (hτ w2 hw2)).2]
      exact h
    · right
      apply hP.reflect a _ _ (liftBelow_le hP a w2) (liftBelow_le hP a w1)
      rw [(liftBelow_spec hP a (hτ w1 hw1)).2, (liftBelow_spec hP a (hτ w2 hw2)).2]
      exact h⟩⟩

lemma liftChain_image {P : Xt → X} (hP : IsCovering P) (a : Xt) (τ : SD X)
    (hτ : ∀ w ∈ τ.1, w ≤ P a) : (liftChain hP a τ hτ).1.image P = τ.1 := by
  unfold liftChain
  simp only
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := τ.1)]
  apply Finset.image_congr
  intro w hw
  exact (liftBelow_spec hP a (hτ w hw)).2

lemma liftChain_le {P : Xt → X} (hP : IsCovering P) (a : Xt) (τ : SD X)
    (hτ : ∀ w ∈ τ.1, w ≤ P a) : ∀ b ∈ (liftChain hP a τ hτ).1, b ≤ a := by
  intro b hb
  unfold liftChain at hb
  simp only [Finset.mem_image] at hb
  obtain ⟨w, _, rfl⟩ := hb
  exact liftBelow_le hP a w

end A4Cov

open A4Cov in
theorem solution {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (P : Xt → X) (hP : IsCovering P) :
    IsCovering (sdMap P hP.mono) := by
  refine ⟨?mono, ?surj, ?dim, ?lu, ?refl, ?lb⟩
  case mono =>
    intro ρ ρ' h
    exact Finset.image_subset_image h
  case surj =>
    intro τ
    obtain ⟨s, hs, htop⟩ := exists_top_of_chain τ.1 τ.2.1 τ.2.2
    obtain ⟨a, rfl⟩ := hP.surj s
    refine ⟨liftChain hP a τ htop, ?_⟩
    apply Subtype.ext
    exact liftChain_image hP a τ htop
  case dim =>
    intro ρ
    show (ρ.1.image P).card - 1 = ρ.1.card - 1
    rw [Finset.card_image_of_injOn (injOn_chain hP ρ)]
  case lu =>
    intro σ ρ hρσ
    rw [le_iff_sub] at hρσ
    obtain ⟨s, hs, hstop⟩ := exists_top_of_chain σ.1 σ.2.1 σ.2.2
    obtain ⟨a, ha, hatop⟩ := exists_top_of_chain ρ.1 ρ.2.1 ρ.2.2
    have hPa : P a ≤ s := hstop _ (hρσ (Finset.mem_image_of_mem P ha))
    obtain ⟨at', ⟨hat1, hat2⟩, huniq⟩ := hP.lift_unique s a hPa
    have hσle : ∀ w ∈ σ.1, w ≤ P at' := by rw [hat1]; exact hstop
    refine ⟨liftChain hP at' σ hσle, ⟨Subtype.ext (liftChain_image hP at' σ hσle), ?_⟩, ?_⟩
    · -- ρ ⊆ the lift
      rw [le_iff_sub]
      intro b hb
      have hbat : b ≤ at' := le_trans (hatop b hb) hat2
      have hPb : P b ∈ σ.1 := hρσ (Finset.mem_image_of_mem P hb)
      have hl := liftBelow_spec hP at' (hσle _ hPb)
      have : liftBelow hP at' (P b) = b := lift_eq hP hl.1 hbat hl.2
      unfold liftChain
      simp only [Finset.mem_image]
      exact ⟨P b, hPb, this⟩
    · -- uniqueness
      rintro ρ'' ⟨himg, hρρ''⟩
      have himg' : ρ''.1.image P = σ.1 := congrArg Subtype.val himg
      rw [le_iff_sub] at hρρ''
      obtain ⟨t, ht, httop⟩ := exists_top_of_chain ρ''.1 ρ''.2.1 ρ''.2.2
      have hPt : P t = s := by
        apply le_antisymm
        · exact hstop _ (by rw [← himg']; exact Finset.mem_image_of_mem P ht)
        · have : s ∈ ρ''.1.image P := by rw [himg']; exact hs
          obtain ⟨y, hy, hys⟩ := Finset.mem_image.mp this
          rw [← hys]
          exact hP.mono (httop y hy)
      have hat : a ≤ t := httop a (hρρ'' ha)
      have htat : t = at' := huniq t ⟨hPt, hat⟩
      apply Subtype.ext
      ext b
      constructor
      · intro hb
        have hbat : b ≤ at' := htat ▸ httop b hb
        have hPb : P b ∈ σ.1 := by rw [← himg']; exact Finset.mem_image_of_mem P hb
        have hl := liftBelow_spec hP at' (hσle _ hPb)
        have : liftBelow hP at' (P b) = b := lift_eq hP hl.1 hbat hl.2
        unfold liftChain
        simp only [Finset.mem_image]
        exact ⟨P b, hPb, this⟩
      · intro hb
        unfold liftChain at hb
        simp only [Finset.mem_image] at hb
        obtain ⟨w, hw, rfl⟩ := hb
        have : w ∈ ρ''.1.image P := by rw [himg']; exact hw
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp this
        have hyat : y ≤ at' := htat ▸ httop y hy
        have hl := liftBelow_spec hP at' (hσle _ hw)
        have : liftBelow hP at' (P y) = y := lift_eq hP hl.1 hyat hl.2
        rw [this]
        exact hy
  case refl =>
    intro a b c hba hca hbc
    rw [le_iff_sub] at hba hca ⊢
    intro x hx
    have : P x ∈ c.1.image P := hbc (Finset.mem_image_of_mem P hx)
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
    have : y = x := injOn_chain hP a (hca hy) (hba hx) hyx
    rw [← this]
    exact hy
  case lb =>
    intro a τ hτa
    rw [le_iff_sub] at hτa
    let b : SD Xt := ⟨a.1.filter (fun x => P x ∈ τ.1), ⟨by
        obtain ⟨w, hw⟩ := τ.2.1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hτa hw)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hw⟩⟩, by
        exact IsChain.mono (fun x hx => (Finset.mem_filter.mp hx).1) a.2.2⟩⟩
    refine ⟨b, ?_, ?_⟩
    · rw [le_iff_sub]
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    · apply Subtype.ext
      show (a.1.filter (fun x => P x ∈ τ.1)).image P = τ.1
      ext w
      constructor
      · intro hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        exact (Finset.mem_filter.mp hx).2
      · intro hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hτa hw)
        exact Finset.mem_image_of_mem P (Finset.mem_filter.mpr ⟨hx, hw⟩)
