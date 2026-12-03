-- Prove2me | solution 1 for DivQuotient.theorem_2_forward
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T02:26:26.868058+00:00
-- url     : https://prove2.me/submissions/2580f7bc-70b2-4098-a095-e8a9b05421d1

import Mathlib
import Definitions.hex_cb.hex_0e.Def_DivQuotient_DQ
open MeasureTheory
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem IsCoherent.mono {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) {X Y : Lp ℝ ⊤ P} (hXY : X ≤ Y) :
    φ X ≤ φ Y := h.1.1 X Y hXY
theorem IsCoherent.ca {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) (X : Lp ℝ ⊤ P) (c : ℝ) :
    φ (X + Lp.const ⊤ P c) = φ X + c := h.1.2.1 X c
theorem IsCoherent.ph {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) {l : ℝ} (hl : 0 < l)
    (X : Lp ℝ ⊤ P) : φ (l • X) = l * φ X := h.1.2.2 l X hl
theorem IsCoherent.sub {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) (X Y : Lp ℝ ⊤ P) :
    φ (X + Y) ≤ φ X + φ Y := h.2 X Y
theorem IsCoherent.zero {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) : φ 0 = 0 := by
  have h2 := h.ph (l := 2) (by norm_num) (0 : Lp ℝ ⊤ P)
  rw [smul_zero] at h2
  linarith
theorem IsCoherent.const {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) (c : ℝ) :
    φ (Lp.const ⊤ P c) = c := by
  have h0 := h.ca 0 c
  rw [zero_add, h.zero] at h0
  simpa using h0
theorem IsCoherent.sum_le {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) (m : ℕ)
    (Y : Fin (m + 1) → Lp ℝ ⊤ P) : φ (∑ i, Y i) ≤ ∑ i, φ (Y i) := by
  induction m with
  | zero => rw [Fin.sum_univ_one, Fin.sum_univ_one]
  | succ m ih =>
      rw [Fin.sum_univ_succ (f := Y), Fin.sum_univ_succ (f := fun i => φ (Y i))]
      exact le_trans (h.sub _ _) (add_le_add le_rfl (ih _))
theorem IsCoherent.S_le {n : ℕ} {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) : φ (S X) ≤ ∑ i, φ (X i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h.sum_le m X
theorem sum_const {n : ℕ} (c : Fin n → ℝ) :
    (∑ i, Lp.const (p := ⊤) (μ := P) (c i)) = Lp.const (p := ⊤) (μ := P) (∑ i, c i) := by
  rw [← map_sum]
theorem S_add_const {n : ℕ} (X : Fin n → Lp ℝ ⊤ P) (c : Fin n → ℝ) :
    S (fun i => X i + Lp.const (p := ⊤) (μ := P) (c i))
      = S X + Lp.const (p := ⊤) (μ := P) (∑ i, c i) := by
  simp only [S, Finset.sum_add_distrib, sum_const]
theorem S_smul {n : ℕ} (X : Fin n → Lp ℝ ⊤ P) (l : ℝ) :
    S (l • X) = l • S X := by
  simp only [S, Pi.smul_apply, ← Finset.smul_sum]
theorem EReal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  refine Finset.induction_on s (by simp) (fun a s ha ih => ?_)
  rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
theorem EReal_coe_univ_sum {n : ℕ} (f : Fin n → ℝ) :
    ((∑ i, f i : ℝ) : EReal) = ∑ i, (f i : EReal) :=
  EReal_coe_sum Finset.univ f
end DivQuotient
open MeasureTheory
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
def LevSet (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → EReal) (α : ℝ) (X : Fin n → Lp ℝ ⊤ P) :
    Set ℝ :=
  {β : ℝ | β ∈ IndexSet abar ∧ ρ β (S X) ≤ ∑ i, ρ α (X i)}
theorem alphaStar_eq (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → EReal) (α : ℝ)
    (X : Fin n → Lp ℝ ⊤ P) :
    alphaStar abar ρ α X = min abar (⨅ β ∈ LevSet abar ρ α X, (β : EReal)) := rfl
theorem alphaStar_le_of_mem {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    {X : Fin n → Lp ℝ ⊤ P} {β : ℝ} (h : β ∈ LevSet abar ρ α X) :
    alphaStar abar ρ α X ≤ (β : EReal) :=
  le_trans (min_le_right _ _) (biInf_le (fun β : ℝ => (β : EReal)) h)
theorem le_alphaStar_of_forall {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    {X : Fin n → Lp ℝ ⊤ P} {c : EReal} (hab : c ≤ abar)
    (h : ∀ β ∈ LevSet abar ρ α X, c ≤ (β : EReal)) : c ≤ alphaStar abar ρ α X :=
  le_min hab (le_iInf₂ fun β hβ => h β hβ)
theorem alphaStar_nonneg {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    (hα : α ∈ IndexSet abar) (X : Fin n → Lp ℝ ⊤ P) :
    0 ≤ alphaStar abar ρ α X :=
  le_min (le_of_lt (lt_trans (EReal.coe_pos.mpr hα.1) hα.2))
    (le_iInf₂ fun β hβ => EReal.coe_nonneg.mpr hβ.1.1.le)
theorem alphaStar_mono {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    {X Y : Fin n → Lp ℝ ⊤ P} (h : ∀ β ∈ LevSet abar ρ α Y, β ∈ LevSet abar ρ α X) :
    alphaStar abar ρ α X ≤ alphaStar abar ρ α Y :=
  min_le_min le_rfl
    (le_iInf₂ fun β hβ => biInf_le (fun β : ℝ => (β : EReal)) (h β hβ))
theorem alphaStar_congr {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    {X Y : Fin n → Lp ℝ ⊤ P} (h : ∀ β, β ∈ LevSet abar ρ α X ↔ β ∈ LevSet abar ρ α Y) :
    alphaStar abar ρ α X = alphaStar abar ρ α Y :=
  le_antisymm (alphaStar_mono fun β hβ => (h β).mpr hβ)
    (alphaStar_mono fun β hβ => (h β).mp hβ)
noncomputable def astar (abar : EReal) (r : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ)
    (X : Fin n → Lp ℝ ⊤ P) : EReal :=
  alphaStar abar (fun β X => (r β X : EReal)) α X
noncomputable def dqOf (abar : EReal) (r : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ) :
    (Fin n → Lp ℝ ⊤ P) → EReal :=
  DQ abar (fun β X => (r β X : EReal)) α
theorem dqOf_apply (abar : EReal) (r : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ)
    (X : Fin n → Lp ℝ ⊤ P) : dqOf abar r α X = astar abar r α X / (α : EReal) := rfl
theorem astar_le_of_mem {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    {X : Fin n → Lp ℝ ⊤ P} {β : ℝ}
    (h : β ∈ IndexSet abar ∧ (r β (S X) : EReal) ≤ ∑ i, (r α (X i) : EReal)) :
    astar abar r α X ≤ (β : EReal) :=
  alphaStar_le_of_mem (ρ := fun β X => (r β X : EReal)) h
theorem le_astar_of_forall {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    {X : Fin n → Lp ℝ ⊤ P} {c : EReal} (hab : c ≤ abar)
    (h : ∀ β, β ∈ IndexSet abar → (r β (S X) : EReal) ≤ ∑ i, (r α (X i) : EReal) →
      c ≤ (β : EReal)) : c ≤ astar abar r α X :=
  le_alphaStar_of_forall (ρ := fun β X => (r β X : EReal)) hab fun β hβ => h β hβ.1 hβ.2
theorem astar_nonneg {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    (hα : α ∈ IndexSet abar) (X : Fin n → Lp ℝ ⊤ P) : 0 ≤ astar abar r α X :=
  alphaStar_nonneg (ρ := fun β X => (r β X : EReal)) hα X
theorem astar_mono {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    {X Y : Fin n → Lp ℝ ⊤ P}
    (h : ∀ β, β ∈ IndexSet abar → (r β (S Y) : EReal) ≤ ∑ i, (r α (Y i) : EReal) →
      (r β (S X) : EReal) ≤ ∑ i, (r α (X i) : EReal)) :
    astar abar r α X ≤ astar abar r α Y :=
  alphaStar_mono (ρ := fun β X => (r β X : EReal)) fun β hβ => ⟨hβ.1, h β hβ.1 hβ.2⟩
theorem astar_congr {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    {X Y : Fin n → Lp ℝ ⊤ P}
    (h : ∀ β ∈ IndexSet abar,
      ((r β (S X) : EReal) ≤ ∑ i, (r α (X i) : EReal) ↔
       (r β (S Y) : EReal) ≤ ∑ i, (r α (Y i) : EReal))) :
    astar abar r α X = astar abar r α Y :=
  alphaStar_congr (ρ := fun β X => (r β X : EReal))
    fun β => ⟨fun hβ => ⟨hβ.1, (h β hβ.1).mp hβ.2⟩, fun hβ => ⟨hβ.1, (h β hβ.1).mpr hβ.2⟩⟩
theorem mem_levSet_alpha {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    (hα : α ∈ IndexSet abar) (hsub : IsCoherent (r α)) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) :
    (r α (S X) : EReal) ≤ ∑ i, (r α (X i) : EReal) := by
  rw [← EReal_coe_univ_sum]
  exact EReal.coe_le_coe_iff.mpr (hsub.S_le hn X)
theorem astar_le_alpha {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    (hα : α ∈ IndexSet abar) (hsub : IsCoherent (r α)) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) : astar abar r α X ≤ (α : EReal) :=
  astar_le_of_mem ⟨hα, mem_levSet_alpha hα hsub hn X⟩
theorem abar_pos {abar : EReal} {α : ℝ} (hα : α ∈ IndexSet abar) : 0 < abar :=
  lt_trans (EReal.coe_pos.mpr hα.1) hα.2
theorem alphaStar_eq_zero_of_all {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    (hα : α ∈ IndexSet abar) {X : Fin n → Lp ℝ ⊤ P}
    (hX : ∀ β ∈ IndexSet abar, β ∈ LevSet abar ρ α X) :
    alphaStar abar ρ α X = 0 := by
  have h0 : 0 ≤ alphaStar abar ρ α X := alphaStar_nonneg hα X
  have hleα : alphaStar abar ρ α X ≤ (α : EReal) := alphaStar_le_of_mem (hX α hα)
  have htop : alphaStar abar ρ α X ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top α) hleα
  have hbot : alphaStar abar ρ α X ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero h0).ne'
  set a : EReal := alphaStar abar ρ α X with ha
  have hcoe : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal htop hbot
  have hkey : ∀ β ∈ IndexSet abar, a.toReal ≤ β := by
    intro β hβ
    have hle : a ≤ (β : EReal) := ha ▸ alphaStar_le_of_mem (hX β hβ)
    rw [← hcoe] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have ha0 : 0 ≤ a.toReal := EReal.coe_nonneg.mp (hcoe ▸ h0)
  have haα : a.toReal ≤ α := hkey α hα
  have hnonpos : a.toReal ≤ 0 := by
    by_contra hc
    push_neg at hc
    have hmem : (a.toReal / 2 : ℝ) ∈ IndexSet abar := by
      refine ⟨by linarith, ?_⟩
      have hlt : ((a.toReal / 2 : ℝ) : EReal) < (α : EReal) := by
        rw [EReal.coe_lt_coe_iff]; linarith
      exact lt_trans hlt hα.2
    have hfin : a.toReal ≤ a.toReal / 2 := hkey (a.toReal / 2) hmem
    linarith
  rw [← hcoe, show ((a.toReal : ℝ)) = 0 by linarith, EReal.coe_zero]
theorem astar_zero {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) :
    astar abar r α (0 : Fin n → Lp ℝ ⊤ P) = 0 := by
  refine alphaStar_eq_zero_of_all (ρ := fun β X => (r β X : EReal)) hα fun β hβ => ⟨hβ, ?_⟩
  have hS : S (0 : Fin n → Lp ℝ ⊤ P) = 0 := by
    simp [S]
  rw [hS]
  have hz : ((r β 0 : ℝ) : EReal) = 0 := by
    rw [(hcoh β hβ).zero, EReal.coe_zero]
  have hz' : ((r α 0 : ℝ) : EReal) = 0 := by
    rw [(hcoh α hα).zero, EReal.coe_zero]
  show ((r β 0 : ℝ) : EReal) ≤ ∑ i, ((r α 0 : ℝ) : EReal)
  rw [hz, hz']
  simp
end DivQuotient
open MeasureTheory
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
variable {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
theorem astar_ne_bot (hα : α ∈ IndexSet abar) (X : Fin n → Lp ℝ ⊤ P) :
    astar abar r α X ≠ ⊥ :=
  (lt_of_lt_of_le EReal.bot_lt_zero (astar_nonneg (r := r) hα X)).ne'
theorem coe_toReal_astar (hα : α ∈ IndexSet abar) (hcoh : IsCoherent (r α)) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) : ((astar abar r α X).toReal : EReal) = astar abar r α X :=
  EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top α) (astar_le_alpha hα hcoh hn X)) (astar_ne_bot hα X)
theorem astar_toReal_le (hα : α ∈ IndexSet abar) (hcoh : IsCoherent (r α)) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) : (astar abar r α X).toReal ≤ α :=
  EReal.toReal_le_toReal (astar_le_alpha hα hcoh hn X) (astar_ne_bot hα X) (EReal.coe_ne_top α)
theorem astar_toReal_nonneg (hα : α ∈ IndexSet abar) (hcoh : IsCoherent (r α)) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) : 0 ≤ (astar abar r α X).toReal := by
  have h : (0 : EReal) ≤ astar abar r α X := astar_nonneg (r := r) hα X
  rw [← coe_toReal_astar hα hcoh hn X] at h
  have h' : ((0 : ℝ) : EReal) ≤ ((astar abar r α X).toReal : EReal) := by simpa using h
  exact EReal.coe_le_coe_iff.mp h'
theorem dqOf_eq_coe (hα : α ∈ IndexSet abar) (hcoh : IsCoherent (r α)) (hn : 0 < n)
    (X : Fin n → Lp ℝ ⊤ P) :
    dqOf (n := n) abar r α X = (((astar abar r α X).toReal / α : ℝ) : EReal) := by
  rw [dqOf_apply]
  conv_lhs => rw [← coe_toReal_astar hα hcoh hn X]
  rw [← EReal.coe_div]
theorem axNonneg_dq (hα : α ∈ IndexSet abar) (hcoh : IsCoherent (r α)) (hn : 0 < n) :
    AxNonneg (dqOf (n := n) abar r α) := by
  intro X
  rw [dqOf_eq_coe hα hcoh hn X]
  exact EReal.coe_nonneg.mpr (div_nonneg (astar_toReal_nonneg hα hcoh hn X) hα.1.le)
theorem astar_add_const (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (X : Fin n → Lp ℝ ⊤ P) (c : Fin n → ℝ) :
    astar abar r α (fun i => X i + Lp.const (p := ⊤) (μ := P) (c i)) = astar abar r α X := by
  refine astar_congr fun β hβ => ?_
  have hL : ((r β (S (fun i => X i + Lp.const (p := ⊤) (μ := P) (c i))) : ℝ) : EReal)
      = ((r β (S X) + ∑ i, c i : ℝ) : EReal) := by
    rw [S_add_const, (hcoh β hβ).ca]
  have hsum : (∑ i, (r α ((fun i => X i + Lp.const (p := ⊤) (μ := P) (c i)) i) : ℝ)
        : EReal) = ((∑ i, r α (X i)) + ∑ i, c i : ℝ) := by
    rw [← EReal_coe_univ_sum]
    have h1 : (∑ i, r α (X i + Lp.const (p := ⊤) (μ := P) (c i)))
        = ∑ i, (r α (X i) + c i) :=
      Finset.sum_congr rfl fun i _ => (hcoh α hα).ca (X i) (c i)
    rw [h1, Finset.sum_add_distrib]
  rw [hL, hsum, ← EReal_coe_univ_sum, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith
theorem axLI_dq (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hn : 0 < n) : AxLI (dqOf (n := n) abar r α) := by
  intro X c
  rw [dqOf_apply, dqOf_apply, astar_add_const hα hcoh X c]
theorem astar_smul (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    {l : ℝ} (hl : 0 < l) (X : Fin n → Lp ℝ ⊤ P) :
    astar abar r α (l • X) = astar abar r α X := by
  refine astar_congr fun β hβ => ?_
  have hL : ((r β (S (l • X)) : ℝ) : EReal) = ((l * r β (S X) : ℝ) : EReal) := by
    rw [S_smul, (hcoh β hβ).ph hl]
  have hsum : (∑ i, (r α ((l • X) i) : ℝ) : EReal) = ((l * ∑ i, r α (X i) : ℝ) : EReal) := by
    rw [← EReal_coe_univ_sum]
    have h1 : (∑ i, r α ((l • X) i)) = ∑ i, (l * r α (X i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply]
      exact (hcoh α hα).ph hl (X i)
    rw [h1, ← Finset.mul_sum]
  rw [hL, hsum, ← EReal_coe_univ_sum, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> nlinarith
theorem axSI_dq (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hn : 0 < n) : AxSI (dqOf (n := n) abar r α) := by
  intro l X hl
  rw [dqOf_apply, dqOf_apply, astar_smul hα hcoh hl X]
theorem astar_ratio_le {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n) (hφα : r α = φ)
    {X Y : Fin n → Lp ℝ ⊤ P} (hMarg : MargEquiv φ X Y) (hSXY : S X ≤ S Y) :
    dqOf (n := n) abar r α X ≤ dqOf (n := n) abar r α Y := by
  have hcohα : IsCoherent (r α) := hcoh α hα
  have hsum_eq : (∑ i, (r α (Y i) : EReal)) = ∑ i, (r α (X i) : EReal) := by
    rw [← EReal_coe_univ_sum, ← EReal_coe_univ_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hφα, hMarg i]
  have hmono : astar abar r α X ≤ astar abar r α Y := by
    refine astar_mono fun β hβ hcond => ?_
    calc ((r β (S X) : ℝ) : EReal) ≤ ((r β (S Y) : ℝ) : EReal) :=
          EReal.coe_le_coe ((hcoh β hβ).mono hSXY)
      _ ≤ ∑ i, (r α (Y i) : EReal) := hcond
      _ = ∑ i, (r α (X i) : EReal) := hsum_eq
  rw [dqOf_eq_coe hα hcohα hn X, dqOf_eq_coe hα hcohα hn Y]
  refine EReal.coe_le_coe ((div_le_div_iff_of_pos_right hα.1).mpr ?_)
  exact EReal.toReal_le_toReal hmono (astar_ne_bot hα X)
    (ne_top_of_le_ne_top (EReal.coe_ne_top α) (astar_le_alpha hα hcohα hn Y))
theorem axR_dq {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n) (hφα : r α = φ) :
    AxR φ (dqOf (n := n) abar r α) := by
  intro X Y hMarg hSXY
  exact astar_ratio_le hα hcoh hn hφα hMarg hSXY
theorem dqOf_zero (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) :
    dqOf (n := n) abar r α (0 : Fin n → Lp ℝ ⊤ P) = 0 := by
  rw [dqOf_apply, astar_zero hα hcoh, EReal.zero_div]
theorem dqOf_duplicate_le_one (hα : α ∈ IndexSet abar) (hcoh : IsCoherent (r α))
    (hn : 0 < n) (X : Lp ℝ ⊤ P) : dqOf (n := n) abar r α (fun _ => X) ≤ 1 := by
  rw [dqOf_eq_coe (X := fun _ => X) hα hcoh hn, ← EReal.coe_one, EReal.coe_le_coe_iff]
  exact (div_le_one hα.1).mpr (astar_toReal_le hα hcoh hn _)
theorem dqOf_worse_ge_one {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ)
    {Y : Fin n → Lp ℝ ⊤ P} (hY : IsWorseThanDuplicate φ Y) :
    1 ≤ dqOf (n := n) abar r α Y := by
  have hndec : (α : EReal) ≤ astar abar r α Y := by
    refine le_astar_of_forall (r := r) hα.2.le fun β hβ hcond => ?_
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push_neg at hlt
    obtain ⟨X₀, hφlt, hSle⟩ := hY
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmono : r β ((n : ℝ) • X₀) ≤ r β (S Y) := (hcoh β hβ).mono hSle
    have hph : r β ((n : ℝ) • X₀) = (n : ℝ) * r β X₀ := (hcoh β hβ).ph hnpos X₀
    have hβX : r α X₀ ≤ r β X₀ :=
      EReal.coe_le_coe_iff.mp (hdec β hβ α hα hlt.le X₀)
    have hsumlt : (∑ i, r α (Y i)) < (n : ℝ) * φ X₀ := by
      have h1 : (∑ i, r α (Y i)) < ∑ _i : Fin n, φ X₀ := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
        · rw [hφα]
          exact (hφlt i).le
        · rw [hφα]
          exact hφlt ⟨0, hn⟩
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hle1 : (n : ℝ) * φ X₀ ≤ r β (S Y) := by
      calc (n : ℝ) * φ X₀ = (n : ℝ) * r α X₀ := by rw [hφα]
        _ ≤ (n : ℝ) * r β X₀ := mul_le_mul_of_nonneg_left hβX hnpos.le
        _ = r β ((n : ℝ) • X₀) := hph.symm
        _ ≤ r β (S Y) := hmono
    have hc : ((r β (S Y) : ℝ) : EReal) ≤ ∑ i, (r α (Y i) : EReal) := hcond
    rw [← EReal_coe_univ_sum] at hc
    have : (n : ℝ) * φ X₀ ≤ ∑ i, r α (Y i) :=
      EReal.coe_le_coe_iff.mp (le_trans (EReal.coe_le_coe hle1) hc)
    linarith
  have hcohα : IsCoherent (r α) := hcoh α hα
  rw [dqOf_eq_coe hα hcohα hn, ← EReal.coe_one, EReal.coe_le_coe_iff, le_div_iff₀ hα.1, one_mul]
  have hc : ((α : ℝ) : EReal) ≤ ((astar abar r α Y).toReal : EReal) := by
    rw [coe_toReal_astar hα hcohα hn Y]
    exact hndec
  exact EReal.coe_le_coe_iff.mp hc
theorem axN_dq {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ) :
    AxN φ (dqOf (n := n) abar r α) :=
  ⟨dqOf_zero hα hcoh, fun X => dqOf_duplicate_le_one hα (hcoh α hα) hn X,
    fun _Y hY => dqOf_worse_ge_one hα hcoh hn hdec hφα hY⟩
end DivQuotient
open MeasureTheory
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem Lp_le_const_norm (f : Lp ℝ ⊤ P) : f ≤ Lp.const (p := ⊤) (μ := P) ‖f‖ := by
  refine (Lp.coeFn_le f (Lp.const (p := ⊤) (μ := P) ‖f‖)).mp ?_
  have hbdd : eLpNorm (⇑f) ⊤ P ≠ ⊤ := (MemLp.eLpNorm_lt_top (Lp.memLp f)).ne
  have h1 : ∀ᵐ x ∂P, ‖f x‖ₑ ≤ eLpNorm (⇑f) ⊤ P := by
    have h := ae_le_eLpNormEssSup (f := (⇑f)) (μ := P)
    rwa [← eLpNorm_exponent_top] at h
  filter_upwards [h1, Lp.coeFn_const (p := ⊤) (μ := P) ‖f‖] with x hx hc
  rw [hc]
  show f x ≤ ‖f‖
  have h2 : ‖f x‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal hbdd, ofReal_norm]
    exact hx
  exact le_trans (le_abs_self _) h2
theorem le_posPart (f : Lp ℝ ⊤ P) : f ≤ Lp.posPart f := by
  refine (Lp.coeFn_le f (Lp.posPart f)).mp ?_
  filter_upwards [Lp.coeFn_posPart f] with x hx
  rw [hx]
  exact le_max_left _ _
theorem posPart_nonneg (f : Lp ℝ ⊤ P) : (0 : Lp ℝ ⊤ P) ≤ Lp.posPart f := by
  refine (Lp.coeFn_le (0 : Lp ℝ ⊤ P) (Lp.posPart f)).mp ?_
  filter_upwards [Lp.coeFn_posPart f, Lp.coeFn_zero (p := ⊤) (μ := P) (E := ℝ)] with x hx h0
  rw [hx, h0]
  exact le_max_right _ _
theorem le_add_posPart_sub (f g : Lp ℝ ⊤ P) : f ≤ g + Lp.posPart (f - g) := by
  have h1 : f - g ≤ Lp.posPart (f - g) := le_posPart (f - g)
  calc f = g + (f - g) := by abel
    _ ≤ g + Lp.posPart (f - g) := by gcongr
theorem IsCoherent.le_add_norm_posPart {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ)
    (A B : Lp ℝ ⊤ P) : φ A ≤ φ B + ‖Lp.posPart (A - B)‖ := by
  set w : Lp ℝ ⊤ P := Lp.posPart (A - B) with hw
  have hA : φ A ≤ φ (B + w) := h.mono (le_add_posPart_sub A B)
  have hnorm : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
  have hwle : w ≤ Lp.const (p := ⊤) (μ := P) ‖w‖ := Lp_le_const_norm w
  have hneg : w - Lp.const (p := ⊤) (μ := P) ‖w‖ ≤ 0 := by
    have hc : Lp.const (p := ⊤) (μ := P) ‖w‖ - Lp.const (p := ⊤) (μ := P) ‖w‖ = 0 := sub_self _
    calc w - Lp.const (p := ⊤) (μ := P) ‖w‖
        ≤ Lp.const (p := ⊤) (μ := P) ‖w‖ - Lp.const (p := ⊤) (μ := P) ‖w‖ := by gcongr
      _ = 0 := hc
  have hsplit : B + w = (B + Lp.const (p := ⊤) (μ := P) ‖w‖) + (w - Lp.const (p := ⊤) (μ := P) ‖w‖) := by
    abel
  have hsub := h.sub (B + Lp.const (p := ⊤) (μ := P) ‖w‖) (w - Lp.const (p := ⊤) (μ := P) ‖w‖)
  have hca : φ (B + Lp.const (p := ⊤) (μ := P) ‖w‖) = φ B + ‖w‖ := h.ca B ‖w‖
  have hneg0 : φ (w - Lp.const (p := ⊤) (μ := P) ‖w‖) ≤ 0 := by
    have h1 : φ (w - Lp.const (p := ⊤) (μ := P) ‖w‖) ≤ φ 0 := h.mono hneg
    rwa [h.zero] at h1
  rw [hsplit] at hA
  linarith
theorem IsCoherent.add_norm_posPart_le {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ)
    (A B : Lp ℝ ⊤ P) : φ B ≤ φ A + ‖Lp.posPart (B - A)‖ :=
  h.le_add_norm_posPart B A
end DivQuotient
open MeasureTheory Filter Topology
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
variable {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
theorem astar_eventually_ge {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ)
    (Y : ℕ → Fin n → Lp ℝ ⊤ P) (X : Fin n → Lp ℝ ⊤ P) (hMarg : ∀ k, MargEquiv φ (Y k) X)
    (hconv : Tendsto (fun k => ‖Lp.posPart (S X - S (Y k))‖) atTop (𝓝 0))
    {β' : ℝ} (hβ'mem : β' ∈ IndexSet abar) (hβ'lt : (β' : EReal) < astar abar r α X) :
    ∀ᶠ k in atTop, (β' : EReal) ≤ astar abar r α (Y k) := by
  have hnotmem : β' ∉ LevSet abar (fun β X => (r β X : EReal)) α X := by
    intro hmem
    exact absurd (astar_le_of_mem (r := r) hmem) (not_le.mpr hβ'lt)
  have hcond_false : ¬ ((r β' (S X) : EReal) ≤ ∑ i, (r α (X i) : EReal)) :=
    fun hc => hnotmem ⟨hβ'mem, hc⟩
  have hreal : (∑ i, r α (X i)) < r β' (S X) := by
    have h := lt_of_not_ge hcond_false
    rwa [← EReal_coe_univ_sum, EReal.coe_lt_coe_iff] at h
  have hgap : 0 < r β' (S X) - ∑ i, r α (X i) := by linarith
  have hev : ∀ᶠ k in atTop, ‖Lp.posPart (S X - S (Y k))‖ < r β' (S X) - ∑ i, r α (X i) :=
    hconv.eventually (Iio_mem_nhds hgap)
  have hsumY : ∀ k, (∑ i, (r α (Y k i) : EReal)) = ∑ i, (r α (X i) : EReal) := by
    intro k
    rw [← EReal_coe_univ_sum, ← EReal_coe_univ_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hφα, hMarg k i]
  filter_upwards [hev] with k hk
  have hgt : (∑ i, (r α (Y k i) : EReal)) < (r β' (S (Y k)) : EReal) := by
    rw [hsumY k, ← EReal_coe_univ_sum, EReal.coe_lt_coe_iff]
    have hstep := (hcoh β' hβ'mem).le_add_norm_posPart (S X) (S (Y k))
    linarith
  refine le_astar_of_forall (r := r) hβ'mem.2.le fun γ hγ hcondγ => ?_
  rw [EReal.coe_le_coe_iff]
  by_contra hle
  push_neg at hle
  have hmon : ((r β' (S (Y k)) : ℝ) : EReal) ≤ ((r γ (S (Y k)) : ℝ) : EReal) :=
    hdec γ hγ β' hβ'mem hle.le (S (Y k))
  exact absurd (le_trans hmon hcondγ) (not_le.mpr hgt)
theorem dq_tendsto_zero {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ)
    (Y : ℕ → Fin n → Lp ℝ ⊤ P) (X : Fin n → Lp ℝ ⊤ P) (hMarg : ∀ k, MargEquiv φ (Y k) X)
    (hconv : Tendsto (fun k => ‖Lp.posPart (S X - S (Y k))‖) atTop (𝓝 0)) :
    Tendsto (fun k => max ((astar abar r α X).toReal / α - (astar abar r α (Y k)).toReal / α) 0)
      atTop (𝓝 0) := by
  have hcohα : IsCoherent (r α) := hcoh α hα
  have haX0 : 0 ≤ (astar abar r α X).toReal := astar_toReal_nonneg hα hcohα hn X
  have haXα : (astar abar r α X).toReal ≤ α := astar_toReal_le hα hcohα hn X
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmain : ∀ᶠ k in atTop,
      max ((astar abar r α X).toReal / α - (astar abar r α (Y k)).toReal / α) 0 ≤ ε / 2 := by
    rcases eq_or_lt_of_le haX0 with hzero | hpos
    · -- `α*(X) = 0`: the difference is never positive
      filter_upwards with k
      have hk0 : 0 ≤ (astar abar r α (Y k)).toReal := astar_toReal_nonneg hα hcohα hn (Y k)
      have hX0 : (astar abar r α X).toReal / α = 0 := by rw [← hzero, zero_div]
      have hle : (astar abar r α X).toReal / α - (astar abar r α (Y k)).toReal / α ≤ 0 := by
        have hk0' : 0 ≤ (astar abar r α (Y k)).toReal / α := div_nonneg hk0 hα.1.le
        linarith
      exact le_trans (max_le hle (by linarith)) (by linarith)
    · -- choose the level `β'` just below `α*(X)`
      set a : ℝ := (astar abar r α X).toReal with ha
      have hapos : 0 < a := hpos
      have hεα : 0 < ε * α / 4 := by
        have h0 : 0 < ε * α := mul_pos hε hα.1
        linarith
      set β' : ℝ := max (a / 2) (a - ε * α / 4) with hβ'
      have hβ'pos : 0 < β' := lt_of_lt_of_le (by linarith : 0 < a / 2) (le_max_left _ _)
      have hβ'lt : β' < a := max_lt (by linarith) (by linarith)
      have hβ'le : β' ≤ a := le_of_lt hβ'lt
      have hβ'ge : a - ε * α / 4 ≤ β' := le_max_right _ _
      have hβ'mem : β' ∈ IndexSet abar := by
        refine ⟨hβ'pos, ?_⟩
        have h1 : (β' : EReal) < (α : EReal) := by
          rw [EReal.coe_lt_coe_iff]
          exact lt_of_lt_of_le hβ'lt haXα
        exact lt_trans h1 hα.2
      have hastar_lt : (β' : EReal) < astar abar r α X := by
        rw [← coe_toReal_astar hα hcohα hn X]
        exact EReal.coe_lt_coe hβ'lt
      have hev := astar_eventually_ge hα hcoh hdec hφα Y X hMarg hconv hβ'mem hastar_lt
      filter_upwards [hev] with k hk
      have hk' : β' ≤ (astar abar r α (Y k)).toReal := by
        rw [← coe_toReal_astar hα hcohα hn (Y k)] at hk
        exact EReal.coe_le_coe_iff.mp hk
      have hdiff : a / α - (astar abar r α (Y k)).toReal / α ≤ ε / 2 := by
        have h1 : a / α - (astar abar r α (Y k)).toReal / α ≤ a / α - β' / α := by
          have : β' / α ≤ (astar abar r α (Y k)).toReal / α :=
            div_le_div_of_nonneg_right hk' hα.1.le
          linarith
        have h2 : a / α - β' / α ≤ ε / 2 := by
          rw [div_sub_div_same, div_le_iff₀ hα.1]
          nlinarith
        linarith
      exact max_le hdiff (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hmain
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
  linarith
theorem axC_dq {φ : Lp ℝ ⊤ P → ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ) :
    AxC φ (dqOf (n := n) abar r α) := by
  intro Y X hMarg hconv
  have hcohα : IsCoherent (r α) := hcoh α hα
  have hfun : (fun k => max (dqOf (n := n) abar r α X - dqOf (n := n) abar r α (Y k)) 0)
      = fun k => (((max ((astar abar r α X).toReal / α - (astar abar r α (Y k)).toReal / α) 0)
          : ℝ) : EReal) := by
    funext k
    rw [dqOf_eq_coe hα hcohα hn X, dqOf_eq_coe hα hcohα hn (Y k), ← EReal.coe_sub,
      show (0 : EReal) = ((0 : ℝ) : EReal) from EReal.coe_zero.symm]
    rcases le_total 0 ((astar abar r α X).toReal / α - (astar abar r α (Y k)).toReal / α) with h | h
    · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]
    · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  rw [hfun]
  have hcoet := (EReal.tendsto_coe (f := atTop)
    (m := fun k => max ((astar abar r α X).toReal / α - (astar abar r α (Y k)).toReal / α) 0)
    (a := 0)).mpr (dq_tendsto_zero hα hcoh hn hdec hφα Y X hMarg hconv)
  simpa using hcoet
end DivQuotient
open MeasureTheory Filter Topology
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
theorem theorem_2_if_of_axPC {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    (hn : 0 < n) (φ : Lp ℝ ⊤ P → ℝ) (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ)
    (hPC : AxPC (dqOf (n := n) abar r α)) :
    AxNonneg (dqOf (n := n) abar r α) ∧ AxLI (dqOf (n := n) abar r α) ∧
      AxSI (dqOf (n := n) abar r α) ∧ AxR φ (dqOf (n := n) abar r α) ∧
      AxN φ (dqOf (n := n) abar r α) ∧ AxC φ (dqOf (n := n) abar r α) ∧
      AxPC (dqOf (n := n) abar r α) :=
  ⟨axNonneg_dq hα (hcoh α hα) hn, axLI_dq hα hcoh hn, axSI_dq hα hcoh hn,
    axR_dq hα hcoh hn hφα, axN_dq hα hcoh hn hdec hφα, axC_dq hα hcoh hn hdec hφα, hPC⟩
theorem theorem_2_if {abar : EReal} {ρ : ℝ → Lp ℝ ⊤ P → EReal} {α : ℝ}
    (hn : 0 < n) (φ : Lp ℝ ⊤ P → ℝ)
    (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (r : ℝ → Lp ℝ ⊤ P → ℝ)
    (hα : α ∈ IndexSet abar) (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ)
    (hρ : ρ = fun β X => (r β X : EReal))
    (hD : D = DQ abar ρ α) (hPC : AxPC D) :
    AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D := by
  subst hρ
  subst hD
  exact theorem_2_if_of_axPC hn φ hα hcoh hdec hφα hPC
end DivQuotient
open MeasureTheory Filter Topology
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
variable {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
theorem IsCoherent.smul_nonneg {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) {c : ℝ} (hc : 0 ≤ c)
    (X : Lp ℝ ⊤ P) : φ (c • X) = c * φ X := by
  rcases eq_or_lt_of_le hc with h0 | hpos
  · rw [← h0, zero_smul, h.zero, zero_mul]
  · exact h.ph hpos X
theorem IsCoherent.smul_of_nonneg {φ : Lp ℝ ⊤ P → ℝ} (h : IsCoherent φ) {c : ℝ} (hc : 0 < c)
    (X : Lp ℝ ⊤ P) : φ (c • X) = c * φ X :=
  h.ph hc X
noncomputable def Psi (r : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ) (X : Fin n → Lp ℝ ⊤ P) (β : ℝ)
    (w : Fin n → ℝ) : ℝ :=
  r β (∑ i, w i • X i) - ∑ i, w i * r α (X i)
theorem mem_levSet_iff {r : ℝ → Lp ℝ ⊤ P → ℝ} (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hα : α ∈ IndexSet abar) {X : Fin n → Lp ℝ ⊤ P} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {β : ℝ} (hβ : β ∈ IndexSet abar) :
    β ∈ LevSet abar (fun β X => (r β X : EReal)) α (fun i => w i • X i) ↔
      Psi r α X β w ≤ 0 := by
  have hsum : (∑ i, (r α ((fun i => w i • X i) i) : ℝ)) = ∑ i, w i * r α (X i) :=
    Finset.sum_congr rfl fun i _ => (hcoh α hα).smul_nonneg (hw i) (X i)
  constructor
  · intro h
    have h2 := h.2
    rw [← EReal_coe_univ_sum, hsum, EReal.coe_le_coe_iff] at h2
    exact sub_nonpos.mpr h2
  · intro h
    refine ⟨hβ, ?_⟩
    rw [← EReal_coe_univ_sum, hsum, EReal.coe_le_coe_iff]
    exact sub_nonpos.mp h
theorem Psi_antitone {r : ℝ → Lp ℝ ⊤ P → ℝ}
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal)))
    {X : Fin n → Lp ℝ ⊤ P} {β γ : ℝ} (hβ : β ∈ IndexSet abar) (hγ : γ ∈ IndexSet abar)
    (hle : β ≤ γ) (w : Fin n → ℝ) : Psi r α X γ w ≤ Psi r α X β w := by
  have h := EReal.coe_le_coe_iff.mp (hdec β hβ γ hγ hle (∑ i, w i • X i))
  have h2 : r γ (∑ i, w i • X i) ≤ r β (∑ i, w i • X i) := h
  simp only [Psi]
  linarith
theorem Psi_convex {r : ℝ → Lp ℝ ⊤ P → ℝ} (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    {X : Fin n → Lp ℝ ⊤ P} {β : ℝ} (hβ : β ∈ IndexSet abar) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) {w w' : Fin n → ℝ} :
    Psi r α X β (fun i => (l • w + (1 - l) • w') i)
      ≤ l * Psi r α X β w + (1 - l) * Psi r α X β w' := by
  have h1 : 0 ≤ 1 - l := by linarith
  have hcohβ : IsCoherent (r β) := hcoh β hβ
  have hsum : (∑ i, ((l • w + (1 - l) • w') i) • X i)
      = ∑ i, (l • w i) • X i + ∑ i, ((1 - l) • w' i) • X i := by
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  have hsum1 : (∑ i, (l • w i) • X i) = l • (∑ i, w i • X i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul l (w i) (X i)
  have hsum2 : (∑ i, ((1 - l) • w' i) • X i) = (1 - l) • (∑ i, w' i • X i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul (1 - l) (w' i) (X i)
  have hsub := hcohβ.sub (l • (∑ i, w i • X i)) ((1 - l) • (∑ i, w' i • X i))
  rw [hcohβ.smul_nonneg (X := ∑ i, w i • X i) hl0,
    hcohβ.smul_nonneg (X := ∑ i, w' i • X i) h1] at hsub
  have hlin : (∑ i, ((l • w + (1 - l) • w') i) * r α (X i))
      = l * (∑ i, w i * r α (X i)) + (1 - l) * (∑ i, w' i * r α (X i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply]; ring
  simp only [Psi]
  rw [hsum, hsum1, hsum2, hlin]
  linarith
theorem exists_index_gt {c : ℝ} (hc0 : 0 ≤ c) (hcab : (c : EReal) < abar) :
    ∃ t : ℝ, t ∈ IndexSet abar ∧ c < t := by
  have hbot : abar ≠ ⊥ := ne_of_gt (lt_of_le_of_lt (bot_le : (⊥ : EReal) ≤ (c : EReal)) hcab)
  by_cases htop : abar = ⊤
  · refine ⟨c + 1, ⟨by linarith, ?_⟩, by linarith⟩
    rw [htop]; exact EReal.coe_lt_top _
  · have hR : c < abar.toReal := by
      have h1 : ((c : ℝ) : EReal) < ((abar.toReal : ℝ) : EReal) := by
        rwa [EReal.coe_toReal htop hbot]
      exact EReal.coe_lt_coe_iff.mp h1
    have hApos : 0 < abar.toReal := lt_of_le_of_lt hc0 hR
    have hmid : c < (c + abar.toReal) / 2 := by linarith
    refine ⟨(c + abar.toReal) / 2, ⟨by linarith, ?_⟩, hmid⟩
    have h2 : (((c + abar.toReal) / 2 : ℝ) : EReal) < ((abar.toReal : ℝ) : EReal) :=
      EReal.coe_lt_coe (by linarith)
    rwa [EReal.coe_toReal htop hbot] at h2
theorem iInf_gt_eq {c : ℝ} (hc0 : 0 ≤ c) (hcab : (c : EReal) < abar) :
    (⨅ β ∈ {β : ℝ | β ∈ IndexSet abar ∧ c < β}, (β : EReal)) = (c : EReal) := by
  have hc0' : ((0 : ℝ) : EReal) ≤ (c : EReal) := EReal.coe_le_coe hc0
  refine le_antisymm ?_ (le_iInf₂ fun β hβ => EReal.coe_le_coe hβ.2.le)
  obtain ⟨t, htmem, hct⟩ := exists_index_gt (abar := abar) hc0 hcab
  set d : EReal := ⨅ β ∈ {β : ℝ | β ∈ IndexSet abar ∧ c < β}, (β : EReal) with hd
  have hd_le_t : d ≤ (t : EReal) := biInf_le (fun β : ℝ => (β : EReal)) ⟨htmem, hct⟩
  have hd_lt_abar : d < abar := lt_of_le_of_lt hd_le_t htmem.2
  have hd_top : d ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hd_lt_abar le_top)
  by_contra hcon
  push_neg at hcon
  have hd_bot : d ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero (le_trans hc0' hcon.le)).ne'
  have hcoe : ((d.toReal : ℝ) : EReal) = d := EReal.coe_toReal hd_top hd_bot
  have hcd : c < d.toReal := by
    have h1 : (c : EReal) < ((d.toReal : ℝ) : EReal) := by rw [hcoe]; exact hcon
    exact EReal.coe_lt_coe_iff.mp h1
  set s : ℝ := (c + d.toReal) / 2 with hs
  have hcs : c < s := by simp only [hs]; linarith
  have hsd : s < d.toReal := by simp only [hs]; linarith
  have hs0 : 0 < s := lt_of_le_of_lt hc0 hcs
  have hsd' : ((s : ℝ) : EReal) < d := by
    rw [← hcoe]; exact EReal.coe_lt_coe hsd
  have hsab : (s : EReal) < abar := lt_trans hsd' hd_lt_abar
  have hmem : s ∈ {β : ℝ | β ∈ IndexSet abar ∧ c < β} := ⟨⟨hs0, hsab⟩, hcs⟩
  have hle_s : d ≤ (s : EReal) := by
    rw [hd]
    exact biInf_le (fun β : ℝ => (β : EReal)) hmem
  rw [← hcoe] at hle_s
  have h2 : d.toReal ≤ s := EReal.coe_le_coe_iff.mp hle_s
  linarith
end DivQuotient
open MeasureTheory Filter Topology
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
variable {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
theorem astar_unfold (w : Fin n → ℝ) (X : Fin n → Lp ℝ ⊤ P) :
    astar abar r α (fun i => w i • X i)
      = min abar (⨅ γ ∈ LevSet abar (fun β X => (r β X : EReal)) α (fun i => w i • X i),
          (γ : EReal)) := rfl
theorem Psi_nonpos_of_astar_le {c : ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal)))
    {X : Fin n → Lp ℝ ⊤ P} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hcab : (c : EReal) < abar)
    (hle : astar abar r α (fun i => w i • X i) ≤ (c : EReal))
    {β : ℝ} (hβ : β ∈ IndexSet abar) (hcβ : c < β) : Psi r α X β w ≤ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  set T : Set ℝ := LevSet abar (fun β X => (r β X : EReal)) α (fun i => w i • X i) with hT
  have hlow : (β : EReal) ≤ ⨅ γ ∈ T, (γ : EReal) := by
    refine le_iInf₂ fun γ hγ => ?_
    rw [EReal.coe_le_coe_iff]
    by_contra hle'
    push_neg at hle'
    have hγpsi : Psi r α X γ w ≤ 0 := by
      rw [hT] at hγ
      exact (mem_levSet_iff (abar := abar) hcoh hα hw hγ.1).mp hγ
    have hmon : Psi r α X β w ≤ Psi r α X γ w :=
      Psi_antitone (abar := abar) (α := α) hdec hγ.1 hβ hle'.le w
    linarith
  have hmin : min abar (⨅ γ ∈ T, (γ : EReal)) = ⨅ γ ∈ T, (γ : EReal) := by
    rcases min_cases abar (⨅ γ ∈ T, (γ : EReal)) with ⟨h, _⟩ | ⟨h, _⟩
    · exfalso
      have hastar : astar abar r α (fun i => w i • X i) = abar := by
        rw [astar_unfold]; rw [← hT]; exact h
      rw [hastar] at hle
      exact absurd hle (not_le.mpr hcab)
    · exact h
  have hinf : (⨅ γ ∈ T, (γ : EReal)) ≤ (c : EReal) := by
    have h2 : astar abar r α (fun i => w i • X i)
        = min abar (⨅ γ ∈ T, (γ : EReal)) := by rw [astar_unfold, ← hT]
    rw [h2, hmin] at hle
    exact hle
  exact absurd (EReal.coe_le_coe_iff.mp (le_trans hlow hinf)) (not_le.mpr hcβ)
theorem astar_le_of_forall_Psi {c : ℝ} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    {X : Fin n → Lp ℝ ⊤ P} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hc0 : 0 ≤ c) (hcab : (c : EReal) < abar)
    (h : ∀ β ∈ IndexSet abar, c < β → Psi r α X β w ≤ 0) :
    astar abar r α (fun i => w i • X i) ≤ (c : EReal) := by
  classical
  set T : Set ℝ := LevSet abar (fun β X => (r β X : EReal)) α (fun i => w i • X i) with hT
  have hsub : {β : ℝ | β ∈ IndexSet abar ∧ c < β} ⊆ T := by
    intro β hβ
    rw [hT]
    exact (mem_levSet_iff (abar := abar) hcoh hα hw hβ.1).mpr (h β hβ.1 hβ.2)
  have hinf_le : (⨅ γ ∈ T, (γ : EReal))
      ≤ (⨅ β ∈ {β : ℝ | β ∈ IndexSet abar ∧ c < β}, (β : EReal)) :=
    le_iInf₂ fun β hβ => biInf_le (fun β : ℝ => (β : EReal)) (hsub hβ)
  rw [iInf_gt_eq (abar := abar) hc0 hcab] at hinf_le
  have h2 : astar abar r α (fun i => w i • X i) = min abar (⨅ γ ∈ T, (γ : EReal)) := by
    rw [astar_unfold, ← hT]
  rw [h2]
  exact le_trans (min_le_right _ _) hinf_le
end DivQuotient
open MeasureTheory Filter Topology
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
variable {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
theorem astar_convex_comb {X : Fin n → Lp ℝ ⊤ P} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal)))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {w w' : Fin n → ℝ} (hws : w ∈ stdSimplex ℝ (Fin n))
    (hws' : w' ∈ stdSimplex ℝ (Fin n)) :
    astar abar r α (fun i => (l • w + (1 - l) • w') i • X i)
      ≤ max (astar abar r α (fun i => w i • X i)) (astar abar r α (fun i => w' i • X i)) := by
  classical
  have hw0 : ∀ i, 0 ≤ w i := fun i => hws.1 i
  have hw0' : ∀ i, 0 ≤ w' i := fun i => hws'.1 i
  have hw'' : ∀ i, 0 ≤ (l • w + (1 - l) • w') i := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply]
    exact add_nonneg (mul_nonneg hl0 (hw0 i)) (mul_nonneg (by linarith) (hw0' i))
  set m : EReal := max (astar abar r α (fun i => w i • X i))
    (astar abar r α (fun i => w' i • X i)) with hm
  have haw : astar abar r α (fun i => w i • X i) ≤ (α : EReal) :=
    astar_le_alpha hα (hcoh α hα) hn _
  have haw' : astar abar r α (fun i => w' i • X i) ≤ (α : EReal) :=
    astar_le_alpha hα (hcoh α hα) hn _
  have habar_le : (α : EReal) ≤ abar := hα.2.le
  by_cases hcase : abar ≤ m
  · -- `ᾱ ≤ m`: `α* ≤ ᾱ` trivially
    calc astar abar r α (fun i => (l • w + (1 - l) • w') i • X i) ≤ (α : EReal) :=
          astar_le_alpha hα (hcoh α hα) hn _
      _ ≤ abar := habar_le
      _ ≤ m := hcase
  · -- `m < ᾱ`: use the tail criterion
    have hm_le : m ≤ (α : EReal) := max_le haw haw'
    have hm_top : m ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hm_le (lt_of_lt_of_le hα.2 le_top))
    have hm_bot : m ≠ ⊥ :=
      (lt_of_lt_of_le EReal.bot_lt_zero
        (le_trans (astar_nonneg hα (fun i => w i • X i)) (le_max_left _ _))).ne'
    have hmcoe : ((m.toReal : ℝ) : EReal) = m := EReal.coe_toReal hm_top hm_bot
    have hm0 : 0 ≤ m.toReal := by
      have h1 : (0 : EReal) ≤ m :=
        le_trans (astar_nonneg hα (fun i => w i • X i)) (le_max_left _ _)
      rw [← hmcoe] at h1
      have h2 : ((0 : ℝ) : EReal) ≤ ((m.toReal : ℝ) : EReal) := by simpa using h1
      exact EReal.coe_le_coe_iff.mp h2
    have hmab : (m.toReal : EReal) < abar := by rw [hmcoe]; exact lt_of_not_ge hcase
    rw [← hmcoe]
    refine astar_le_of_forall_Psi (abar := abar) (X := X) hα hcoh hw'' hm0 hmab ?_
    intro β hβ hmβ
    have hβm : m < (β : EReal) := by rw [← hmcoe]; exact EReal.coe_lt_coe hmβ
    have haw_m : astar abar r α (fun i => w i • X i) ≤ m := by
      rw [hm]; exact le_max_left _ _
    have haw'_m : astar abar r α (fun i => w' i • X i) ≤ m := by
      rw [hm]; exact le_max_right _ _
    have h1 : Psi r α X β w ≤ 0 :=
      Psi_nonpos_of_astar_le (abar := abar) (X := X) hα hcoh hdec hw0 hmab
        (by rw [hmcoe]; exact haw_m) hβ hmβ
    have h2 : Psi r α X β w' ≤ 0 :=
      Psi_nonpos_of_astar_le (abar := abar) (X := X) hα hcoh hdec hw0' hmab
        (by rw [hmcoe]; exact haw'_m) hβ hmβ
    have h3 := Psi_convex (abar := abar) (α := α) (X := X) hcoh hβ hl0 hl1 (w := w) (w' := w')
    have h4 : l * Psi r α X β w + (1 - l) * Psi r α X β w' ≤ 0 := by
      have h5 : l * Psi r α X β w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0 h1
      have h6 : (1 - l) * Psi r α X β w' ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
      linarith
    linarith
theorem max_coe (x y : ℝ) : max ((x : ℝ) : EReal) ((y : ℝ) : EReal) = ((max x y : ℝ) : EReal) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]
theorem dqOf_convex_comb {X : Fin n → Lp ℝ ⊤ P} (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal)))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {w w' : Fin n → ℝ} (hws : w ∈ stdSimplex ℝ (Fin n))
    (hws' : w' ∈ stdSimplex ℝ (Fin n)) :
    dqOf (n := n) abar r α (fun i => (l • w + (1 - l) • w') i • X i)
      ≤ max (dqOf (n := n) abar r α (fun i => w i • X i))
          (dqOf (n := n) abar r α (fun i => w' i • X i)) := by
  have hcohα : IsCoherent (r α) := hcoh α hα
  have h := astar_convex_comb (X := X) hα hcoh hn hdec hl0 hl1 hws hws'
  have hbotW : astar abar r α (fun i => (l • w + (1 - l) • w') i • X i) ≠ ⊥ :=
    astar_ne_bot hα _
  have hbot1 : astar abar r α (fun i => w i • X i) ≠ ⊥ := astar_ne_bot hα _
  have hbot2 : astar abar r α (fun i => w' i • X i) ≠ ⊥ := astar_ne_bot hα _
  have htop1 : astar abar r α (fun i => w i • X i) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top α) (astar_le_alpha hα hcohα hn _)
  have htop2 : astar abar r α (fun i => w' i • X i) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top α) (astar_le_alpha hα hcohα hn _)
  rw [dqOf_eq_coe hα hcohα hn, dqOf_eq_coe hα hcohα hn, dqOf_eq_coe hα hcohα hn, max_coe]
  refine EReal.coe_le_coe ?_
  rcases le_total (astar abar r α (fun i => w i • X i))
    (astar abar r α (fun i => w' i • X i)) with hle | hle
  · have h' : astar abar r α (fun i => (l • w + (1 - l) • w') i • X i)
        ≤ astar abar r α (fun i => w' i • X i) := by
      rw [max_eq_right hle] at h
      exact h
    have hreal : (astar abar r α (fun i => (l • w + (1 - l) • w') i • X i)).toReal / α
        ≤ (astar abar r α (fun i => w' i • X i)).toReal / α :=
      div_le_div_of_nonneg_right (EReal.toReal_le_toReal h' hbotW htop2) hα.1.le
    have hle' : (astar abar r α (fun i => w i • X i)).toReal / α
        ≤ (astar abar r α (fun i => w' i • X i)).toReal / α :=
      div_le_div_of_nonneg_right (EReal.toReal_le_toReal hle hbot1 htop2) hα.1.le
    rw [max_eq_right hle']
    exact hreal
  · have h' : astar abar r α (fun i => (l • w + (1 - l) • w') i • X i)
        ≤ astar abar r α (fun i => w i • X i) := by
      rw [max_eq_left hle] at h
      exact h
    have hreal : (astar abar r α (fun i => (l • w + (1 - l) • w') i • X i)).toReal / α
        ≤ (astar abar r α (fun i => w i • X i)).toReal / α :=
      div_le_div_of_nonneg_right (EReal.toReal_le_toReal h' hbotW htop1) hα.1.le
    have hle' : (astar abar r α (fun i => w' i • X i)).toReal / α
        ≤ (astar abar r α (fun i => w i • X i)).toReal / α :=
      div_le_div_of_nonneg_right (EReal.toReal_le_toReal hle hbot2 htop1) hα.1.le
    rw [max_eq_left hle']
    exact hreal
theorem axPC_dq (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β)) (hn : 0 < n)
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) :
    AxPC (dqOf (n := n) abar r α) := by
  intro X d w hw w' hw' a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin n) hw.1 hw'.1 ha hb hab, ?_⟩
  have hb1 : (1 : ℝ) - a = b := by linarith
  have hqc := dqOf_convex_comb (n := n) (abar := abar) (α := α) (X := X) hα hcoh hn hdec
    (l := a) ha (by linarith) hw.1 hw'.1
  rw [hb1] at hqc
  exact le_trans hqc (max_le hw.2 hw'.2)
end DivQuotient
open MeasureTheory Filter Topology
namespace DivQuotient
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
theorem theorem_2_if_eq {abar : EReal} {r : ℝ → Lp ℝ ⊤ P → ℝ} {α : ℝ}
    (hn : 0 < n) (φ : Lp ℝ ⊤ P → ℝ) (hα : α ∈ IndexSet abar)
    (hcoh : ∀ β ∈ IndexSet abar, IsCoherent (r β))
    (hdec : IsDecreasingClass abar (fun β X => (r β X : EReal))) (hφα : r α = φ) :
    AxNonneg (dqOf (n := n) abar r α) ∧ AxLI (dqOf (n := n) abar r α) ∧
      AxSI (dqOf (n := n) abar r α) ∧ AxR φ (dqOf (n := n) abar r α) ∧
      AxN φ (dqOf (n := n) abar r α) ∧ AxC φ (dqOf (n := n) abar r α) ∧
      AxPC (dqOf (n := n) abar r α) :=
  ⟨axNonneg_dq hα (hcoh α hα) hn, axLI_dq hα hcoh hn, axSI_dq hα hcoh hn,
    axR_dq hα hcoh hn hφα, axN_dq hα hcoh hn hdec hφα, axC_dq hα hcoh hn hdec hφα,
    axPC_dq hα hcoh hn hdec⟩
theorem theorem_2_if_statement {n : ℕ} (hn : 0 < n)
    (φ : Lp ℝ ⊤ P → ℝ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (h : ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
      α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
        IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
        D = DQ abar (fun β X => (ρ β X : EReal)) α) :
    AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D := by
  obtain ⟨abar, r, α, hα, hcoh, hdec, hφα, hD⟩ := h
  subst hD
  exact theorem_2_if_eq hn φ hα hcoh hdec hφα
theorem theorem_2_backward {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ)
    (hnl : ¬ IsLinear φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (h : ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
      α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
        IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
        D = DQ abar (fun β X => (ρ β X : EReal)) α) :
    AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D :=
  theorem_2_if_statement (by omega) φ D h
theorem theorem_2_iff_of_forward {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ)
    (hφ : IsCoherent φ) (hnl : ¬ IsLinear φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hfwd : (AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D) →
      ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
        α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
          IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
          D = DQ abar (fun β X => (ρ β X : EReal)) α) :
    (AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D) ↔
      ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
        α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
          IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
          D = DQ abar (fun β X => (ρ β X : EReal)) α :=
  ⟨hfwd, theorem_2_if_statement (by omega) φ D⟩
end DivQuotient
open DivQuotient
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ)
    (hnl : ¬ IsLinear φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (h : ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
      α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
        IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
        D = DQ abar (fun β X => (ρ β X : EReal)) α) :
    AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D := by
  exact DivQuotient.theorem_2_if_statement (by omega) φ D h
