-- Prove2me | solution 1 for QECDecodingHardness.AllThree.transversalCNOTZ_threeDM_answer_decoder
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:55.398582+00:00
-- url     : https://prove2.me/submissions/a3bc0a57-b4a4-4ab7-b875-b288b8807a1f

import Mathlib
import Definitions.hex_66.hex_a2.Def_QECDecodingHardness_AllThree_search_hardness
import Definitions.hex_32.hex_fc.Def_PricingWithTips_ThreeDM
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

section S_Cnot1

namespace QECDecodingHardness.AllThree

theorem mem_surfaceQubits (L : ℕ) (b : Bool) (x y : ℕ) :
    (b, (x, y)) ∈ surfaceQubits L ↔
      (b = false ∧ x < L ∧ y ≤ L) ∨ (b = true ∧ 0 < x ∧ x < L ∧ y < L) := by
  cases b <;> simp [surfaceQubits, List.mem_flatMap, ] <;> omega

theorem mem_surfaceXChecks (L x y : ℕ) :
    (x, y) ∈ surfaceXChecks L ↔ 0 < x ∧ x < L ∧ y ≤ L := by
  simp [surfaceXChecks, squareVertices, List.mem_flatMap, ]; omega

theorem mem_cnotDetectors (L : ℕ) (a : Bool) (x y t : ℕ) :
    (a, (x, y), t) ∈ cnotDetectors L ↔ 0 < x ∧ x < L ∧ y ≤ L ∧ t + 1 < 2 * L := by
  cases a <;> simp [cnotDetectors, List.mem_flatMap, mem_surfaceXChecks] <;> omega

theorem mem_cnotFaults_data (L : ℕ) (a b : Bool) (x y t : ℕ) :
    (Sum.inl (a, (b, (x, y)), t) : CNOTFault) ∈ cnotFaults L ↔
      ((b = false ∧ x < L ∧ y ≤ L) ∨ (b = true ∧ 0 < x ∧ x < L ∧ y < L)) ∧ t + 1 < 2 * L := by
  rw [← mem_surfaceQubits]
  cases a <;> simp [cnotFaults, List.mem_flatMap] <;> omega

theorem mem_cnotFaults_meas (L : ℕ) (a : Bool) (x y j : ℕ) :
    (Sum.inr (a, (x, y), j) : CNOTFault) ∈ cnotFaults L ↔
      (0 < x ∧ x < L ∧ y ≤ L) ∧ 1 ≤ j ∧ j + 2 ≤ 2 * L := by
  rw [← mem_surfaceXChecks]
  have : (∃ x < 2 * L - 2, x + 1 = j) ↔ 1 ≤ j ∧ j + 2 ≤ 2 * L :=
    ⟨fun ⟨x, h1, h2⟩ => by omega, fun h => ⟨j - 1, by omega, by omega⟩⟩
  cases a <;> simp [cnotFaults, List.mem_flatMap, this]

end QECDecodingHardness.AllThree

end S_Cnot1

section S_Cnot2

namespace QECDecodingHardness.AllThree

/-- class points of the tCNOT layout. -/
def IsClass (L : ℕ) (δ : CNOTDetector) : Prop :=
  δ.2.1.1 % 2 = 0 ∧ δ.2.1.2 % 2 = 0 ∧ 2 ≤ δ.2.1.1 ∧ δ.2.1.1 + 2 ≤ L ∧ δ.2.1.2 ≤ L ∧
    δ.2.2 + 1 < 2 * L ∧
    (δ.1 = false → δ.2.2 % 2 = (L + 1) % 2) ∧
    (δ.1 = true → (δ.2.2 + 3 ≤ L ∧ δ.2.2 % 2 = (L + 1) % 2) ∨ (L ≤ δ.2.2 ∧ δ.2.2 % 2 = L % 2))

theorem inc_data (L : ℕ) (a' : Bool) (x' y' t' : ℕ) (a b : Bool) (x y t : ℕ) :
    cnotIncident L (a', (x', y'), t') (Sum.inl (a, (b, (x, y)), t)) ↔
      a' = a ∧ t' = t ∧ ((b = true ∧ x' = x ∧ (y' = y ∨ y' = y + 1)) ∨
        (b = false ∧ y' = y ∧ (x' = x ∨ x' = x + 1))) := by
  cases b <;> simp [cnotIncident, edgeAtVertex] <;> tauto

theorem inc_meas (L : ℕ) (a' : Bool) (x' y' t' : ℕ) (a : Bool) (x y j : ℕ) :
    cnotIncident L (a', (x', y'), t') (Sum.inr (a, (x, y), j)) ↔
      (a' = a ∧ x' = x ∧ y' = y ∧ (t' + 1 = j ∨ t' = j)) ∨
      (a = true ∧ a' = false ∧ j = L - 1 ∧ x' = x ∧ y' = y ∧ t' = L - 1) := by
  simp only [cnotIncident, Prod.mk.injEq]; tauto

/-- Every fault touches at most one class point. -/
theorem class_sep (L : ℕ) (hL : 3 ≤ L) (f : CNOTFault) (d₁ d₂ : CNOTDetector)
    (h₁ : IsClass L d₁) (h₂ : IsClass L d₂)
    (i₁ : cnotIncident L d₁ f) (i₂ : cnotIncident L d₂ f) : d₁ = d₂ := by
  obtain ⟨a₁, ⟨x₁, y₁⟩, t₁⟩ := d₁
  obtain ⟨a₂, ⟨x₂, y₂⟩, t₂⟩ := d₂
  simp only [IsClass] at h₁ h₂
  rcases f with ⟨a, ⟨b, ⟨x, y⟩⟩, t⟩ | ⟨a, ⟨x, y⟩, j⟩
  · rw [inc_data] at i₁ i₂
    obtain ⟨rfl, rfl, hb₁⟩ := i₁
    obtain ⟨rfl, rfl, hb₂⟩ := i₂
    have : x₁ = x₂ ∧ y₁ = y₂ := by omega
    obtain ⟨rfl, rfl⟩ := this; rfl
  · rw [inc_meas] at i₁ i₂
    cases a₁ <;> cases a₂ <;> cases a <;> simp at i₁ i₂ h₁ h₂ ⊢ <;> omega

end QECDecodingHardness.AllThree

end S_Cnot2

section S_Cnot3

namespace QECDecodingHardness.AllThree

open Finset

/-- parity of incidences of a fault set at a detector. -/
noncomputable def incSum (L : ℕ) (F : Finset CNOTFault) (δ : CNOTDetector) : Bit :=
  ∑ f ∈ F, if cnotIncident L δ f then (1 : Bit) else 0

theorem incSum_eq_card (L : ℕ) (F : Finset CNOTFault) (δ : CNOTDetector) :
    incSum L F δ = ((F.filter (fun f => cnotIncident L δ f)).card : Bit) := by
  classical
  unfold incSum
  rw [← sum_filter]; simp

theorem bit_natCast_eq_one {m : ℕ} (h : (m : Bit) = 1) : m % 2 = 1 := by
  have := (ZMod.natCast_eq_natCast_iff' m 1 2).1 (by simpa using h)
  simpa using this

theorem bit_natCast_eq_zero {m : ℕ} (h : (m : Bit) = 0) : m % 2 = 0 := by
  have := (ZMod.natCast_eq_natCast_iff' m 0 2).1 (by simpa using h)
  simpa using this

/-- an even incidence count with one known incident fault yields another. -/
theorem exists_other (L : ℕ) (F : Finset CNOTFault) (w : CNOTDetector)
    (hw : incSum L F w = 0) (f : CNOTFault) (hf : f ∈ F) (hi : cnotIncident L w f) :
    ∃ f' ∈ F, f' ≠ f ∧ cnotIncident L w f' := by
  classical
  rw [incSum_eq_card] at hw
  have h0 := bit_natCast_eq_zero hw
  by_contra hne
  push_neg at hne
  have : F.filter (fun f' => cnotIncident L w f') = {f} := by
    ext f'; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; by_contra h3; exact hne f' h1 h3 h2
    · rintro rfl; exact ⟨hf, hi⟩
  rw [this] at h0; simp at h0

/-- Counting: in a cover of weight at most `|D|` with class defects, every defect is touched
by exactly one fault and every fault touches a defect. -/
theorem exact_counting (L : ℕ) (hL : 3 ≤ L) (D : Finset CNOTDetector)
    (hD : ∀ d ∈ D, IsClass L d) (F : Finset CNOTFault) (hcard : F.card ≤ D.card)
    (hpar : ∀ d ∈ D, incSum L F d = 1) :
    (∀ d ∈ D, (F.filter (fun f => cnotIncident L d f)).card = 1) ∧
    (∀ f ∈ F, ∃ d ∈ D, cnotIncident L d f) := by
  classical
  -- each defect has odd, hence positive, count
  have hpos : ∀ d ∈ D, 1 ≤ (F.filter (fun f => cnotIncident L d f)).card := by
    intro d hd
    have := bit_natCast_eq_one (by rw [← incSum_eq_card]; exact hpar d hd)
    omega
  -- each fault touches at most one defect
  have hsep : ∀ f ∈ F, (D.filter (fun d => cnotIncident L d f)).card ≤ 1 := by
    intro f _
    rw [card_le_one]
    intro d₁ h₁ d₂ h₂
    simp only [mem_filter] at h₁ h₂
    exact class_sep L hL f d₁ d₂ (hD _ h₁.1) (hD _ h₂.1) h₁.2 h₂.2
  -- double counting
  have hdc : ∑ d ∈ D, (F.filter (fun f => cnotIncident L d f)).card =
      ∑ f ∈ F, (D.filter (fun d => cnotIncident L d f)).card := by
    simp only [card_filter]
    exact sum_comm
  have hle : ∑ f ∈ F, (D.filter (fun d => cnotIncident L d f)).card ≤ F.card := by
    calc _ ≤ ∑ _f ∈ F, 1 := sum_le_sum hsep
      _ = F.card := by simp
  have hge : D.card ≤ ∑ d ∈ D, (F.filter (fun f => cnotIncident L d f)).card := by
    calc D.card = ∑ _d ∈ D, 1 := by simp
      _ ≤ _ := sum_le_sum hpos
  constructor
  · intro d hd
    -- sum of terms ≥ 1 equals card, so each term is 1
    have htot : ∑ d ∈ D, (F.filter (fun f => cnotIncident L d f)).card = ∑ _d ∈ D, 1 := by
      simp only [sum_const, smul_eq_mul, mul_one]; omega
    have := (sum_eq_sum_iff_of_le hpos).1 htot.symm d hd
    omega
  · intro f hf
    by_contra hne
    push_neg at hne
    have h0 : (D.filter (fun d => cnotIncident L d f)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact hne
    have hlt : ∑ f ∈ F, (D.filter (fun d => cnotIncident L d f)).card < F.card := by
      calc _ = ∑ g ∈ F.erase f, (D.filter (fun d => cnotIncident L d g)).card := by
              rw [← add_sum_erase F _ hf, h0, zero_add]
        _ ≤ ∑ _g ∈ F.erase f, 1 := sum_le_sum (fun g hg => hsep g (mem_of_mem_erase hg))
        _ = F.card - 1 := by simp [card_erase_of_mem hf]
        _ < F.card := by have := card_pos.2 ⟨f, hf⟩; omega
    omega

theorem unique_at (L : ℕ) (F : Finset CNOTFault) (d : CNOTDetector)
    (h1 : (F.filter (fun f => cnotIncident L d f)).card = 1) {f₁ f₂ : CNOTFault}
    (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) (i₁ : cnotIncident L d f₁) (i₂ : cnotIncident L d f₂) :
    f₁ = f₂ := by
  classical
  have := card_le_one.1 (le_of_eq h1) f₁ (mem_filter.2 ⟨hf₁, i₁⟩) f₂ (mem_filter.2 ⟨hf₂, i₂⟩)
  exact this

end QECDecodingHardness.AllThree

end S_Cnot3

section S_Cnot4

namespace QECDecodingHardness.AllThree

open Finset

inductive Dir | xp | xm | yp | ym | tp | tm
  deriving DecidableEq

def Dir.opp : Dir → Dir
  | .xp => .xm | .xm => .xp | .yp => .ym | .ym => .yp | .tp => .tm | .tm => .tp

/-- the class neighbour at distance two. -/
def nbr : CNOTDetector → Dir → CNOTDetector
  | (a, (x, y), t), .xp => (a, (x + 2, y), t)
  | (a, (x, y), t), .xm => (a, (x - 2, y), t)
  | (a, (x, y), t), .yp => (a, (x, y + 2), t)
  | (a, (x, y), t), .ym => (a, (x, y - 2), t)
  | (a, (x, y), t), .tp => (a, (x, y), t + 2)
  | (a, (x, y), t), .tm => (a, (x, y), t - 2)

/-- the fault from a point towards the middle of a link. -/
def linkFault : CNOTDetector → Dir → CNOTFault
  | (a, (x, y), t), .xp => Sum.inl (a, (false, (x, y)), t)
  | (a, (x, y), t), .xm => Sum.inl (a, (false, (x - 1, y)), t)
  | (a, (x, y), t), .yp => Sum.inl (a, (true, (x, y)), t)
  | (a, (x, y), t), .ym => Sum.inl (a, (true, (x, y - 1)), t)
  | (a, (x, y), t), .tp => Sum.inr (a, (x, y), t + 1)
  | (a, (x, y), t), .tm => Sum.inr (a, (x, y), t)

def tA (L : ℕ) (v : ℕ × ℕ) : CNOTDetector := (true, v, L - 3)
def tB (L : ℕ) (v : ℕ × ℕ) : CNOTDetector := (false, v, L - 1)
def tC (L : ℕ) (v : ℕ × ℕ) : CNOTDetector := (true, v, L)
def fA (L : ℕ) (v : ℕ × ℕ) : CNOTFault := Sum.inr (true, v, L - 2)
def fB (L : ℕ) (v : ℕ × ℕ) : CNOTFault := Sum.inr (true, v, L - 1)
def fC (L : ℕ) (v : ℕ × ℕ) : CNOTFault := Sum.inr (true, v, L)

/-- Local structure of a cover of weight at most `|D|`: each defect's fault is a link fault
towards a class neighbour in `D` (which links back), or one of the three faults of a
complete gate triple. -/
def LinkedOrTriple (L : ℕ) (D : Finset CNOTDetector) (F : Finset CNOTFault)
    (d : CNOTDetector) (f : CNOTFault) : Prop :=
  (∃ k : Dir, nbr d k ∈ D ∧ f = linkFault d k ∧ linkFault (nbr d k) k.opp ∈ F) ∨
  (∃ v : ℕ × ℕ, ((d = tA L v ∧ f = fA L v) ∨ (d = tB L v ∧ f = fB L v) ∨
      (d = tC L v ∧ f = fC L v)) ∧
    tA L v ∈ D ∧ tB L v ∈ D ∧ tC L v ∈ D ∧ fA L v ∈ F ∧ fB L v ∈ F ∧ fC L v ∈ F)

end QECDecodingHardness.AllThree

namespace QECDecodingHardness.AllThree
open Finset

section Structure

variable (L : ℕ) (D : Finset CNOTDetector) (F : Finset CNOTFault)

/-- hypotheses of a cover of weight at most `|D|`. -/
structure CoverHyp : Prop where
  hL : 3 ≤ L
  hD : ∀ d ∈ D, IsClass L d
  hF : ∀ f ∈ F, f ∈ cnotFaults L
  hcard : F.card ≤ D.card
  hpar : ∀ δ ∈ cnotDetectors L, incSum L F δ = if δ ∈ D then 1 else 0

variable {L D F}

theorem CoverHyp.one (H : CoverHyp L D F) (hDdet : ∀ d ∈ D, d ∈ cnotDetectors L) :
    (∀ d ∈ D, (F.filter (fun f => cnotIncident L d f)).card = 1) ∧
    (∀ f ∈ F, ∃ d ∈ D, cnotIncident L d f) :=
  exact_counting L H.hL D H.hD F H.hcard (fun d hd => by rw [H.hpar d (hDdet d hd), if_pos hd])

theorem CoverHyp.partner (H : CoverHyp L D F) (hDdet : ∀ d ∈ D, d ∈ cnotDetectors L)
    {w : CNOTDetector} (hw : w ∈ cnotDetectors L) (hwD : ¬ IsClass L w)
    {f : CNOTFault} (hf : f ∈ F) (hi : cnotIncident L w f) :
    ∃ f' ∈ F, f' ≠ f ∧ cnotIncident L w f' ∧ ∃ d' ∈ D, cnotIncident L d' f' := by
  have hw0 : incSum L F w = 0 := by
    rw [H.hpar w hw, if_neg (fun h => hwD (H.hD w h))]
  obtain ⟨f', hf', hne, hi'⟩ := exists_other L F w hw0 f hf hi
  obtain ⟨d', hd', hid'⟩ := (H.one hDdet).2 f' hf'
  exact ⟨f', hf', hne, hi', d', hd', hid'⟩

end Structure

end QECDecodingHardness.AllThree

end S_Cnot4

section S_Cnot5

namespace QECDecodingHardness.AllThree

open Finset

def Interior (δ : CNOTDetector) : Prop := 2 ≤ δ.2.1.2 ∧ 2 ≤ δ.2.2

/-- the middle detector of a link. -/
def mid : CNOTDetector → Dir → CNOTDetector
  | (a, (x, y), t), .xp => (a, (x + 1, y), t)
  | (a, (x, y), t), .xm => (a, (x - 1, y), t)
  | (a, (x, y), t), .yp => (a, (x, y + 1), t)
  | (a, (x, y), t), .ym => (a, (x, y - 1), t)
  | (a, (x, y), t), .tp => (a, (x, y), t + 1)
  | (a, (x, y), t), .tm => (a, (x, y), t - 1)

theorem inc_link (L : ℕ) (hL : 3 ≤ L) (d : CNOTDetector) (hd : IsClass L d) (hi : Interior d)
    (k : Dir) (δ : CNOTDetector) :
    cnotIncident L δ (linkFault d k) ↔ δ = d ∨ δ = mid d k := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := δ
  simp only [IsClass, Interior] at hd hi
  cases k <;> simp only [linkFault, mid, inc_data, inc_meas, Prod.mk.injEq] <;>
    cases a <;> cases a' <;> simp at hd ⊢ <;> omega

theorem classify (L : ℕ) (d : CNOTDetector) (hd : IsClass L d) (hi : Interior d)
    (f : CNOTFault) (h : cnotIncident L d f) :
    (∃ k, f = linkFault d k) ∨ (∃ v, d = tB L v ∧ f = fB L v) := by
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := d
  simp only [IsClass, Interior] at hd hi
  rcases f with ⟨a, ⟨b, ⟨x, y⟩⟩, t⟩ | ⟨a, ⟨x, y⟩, j⟩
  · rw [inc_data] at h
    obtain ⟨rfl, rfl, hb⟩ := h
    left
    rcases hb with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩
    · exact ⟨.yp, rfl⟩
    · exact ⟨.ym, by simp [linkFault]⟩
    · exact ⟨.xp, rfl⟩
    · exact ⟨.xm, by simp [linkFault]⟩
  · rw [inc_meas] at h
    rcases h with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨.tp, rfl⟩
    · exact Or.inl ⟨.tm, rfl⟩
    · exact Or.inr ⟨_, rfl, rfl⟩

theorem inc_fB (L : ℕ) (hL : 3 ≤ L) (v : ℕ × ℕ) (δ : CNOTDetector) :
    cnotIncident L δ (fB L v) ↔
      δ = (true, v, L - 2) ∨ δ = (true, v, L - 1) ∨ δ = (false, v, L - 1) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := δ
  simp only [fB, inc_meas, Prod.mk.injEq]
  cases a' <;> simp <;> omega

theorem mid_eq (d d' : CNOTDetector) (hd : d.2.1.1 % 2 = 0 ∧ d.2.1.2 % 2 = 0 ∧ 2 ≤ d.2.1.1)
    (hd' : d'.2.1.1 % 2 = 0 ∧ d'.2.1.2 % 2 = 0 ∧ 2 ≤ d'.2.1.1)
    (hi : Interior d) (hi' : Interior d') (k k' : Dir) (h : mid d k = mid d' k') :
    (d = d' ∧ k = k') ∨ (d' = nbr d k ∧ k' = k.opp) := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := d'
  simp only [Interior] at hi hi' hd hd'
  cases k <;> cases k' <;> simp only [mid, nbr, Dir.opp, Prod.mk.injEq] at h ⊢ <;>
    obtain ⟨rfl, h⟩ := h <;>
    simp only [reduceCtorEq, and_false, false_and, or_false, and_true, true_and] <;> omega

theorem mid_gate (L : ℕ) (hL : 3 ≤ L) (d : CNOTDetector) (hd : IsClass L d) (k : Dir)
    (v : ℕ × ℕ) :
    (mid d k = (true, v, L - 2) → d = tA L v ∧ k = .tp) ∧
    (mid d k = (true, v, L - 1) → d = tC L v ∧ k = .tm) := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  obtain ⟨vx, vy⟩ := v
  simp only [IsClass] at hd
  cases k <;> simp only [mid, tA, tC, Prod.mk.injEq, reduceCtorEq, and_false, and_true] <;>
    cases a <;> simp at hd ⊢ <;> omega

theorem mid_det (L : ℕ) (d : CNOTDetector) (hd : IsClass L d) (hi : Interior d) (k : Dir)
    (hdet : d ∈ cnotDetectors L) (hf : linkFault d k ∈ cnotFaults L) :
    mid d k ∈ cnotDetectors L := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [IsClass, Interior] at hd hi
  rw [mem_cnotDetectors] at hdet
  cases k <;> simp only [linkFault, mid, mem_cnotFaults_data, mem_cnotFaults_meas,
    mem_cnotDetectors] at hf ⊢ <;> (try simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or,
      or_false] at hf) <;> omega

theorem mid_ne (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k : Dir) : mid d k ≠ d := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> simp only [mid, ne_eq, Prod.mk.injEq] <;> omega

end QECDecodingHardness.AllThree

end S_Cnot5

section S_Cnot6

namespace QECDecodingHardness.AllThree

open Finset

theorem via {L : ℕ} (hL : 3 ≤ L) {d : CNOTDetector} (hd : IsClass L d) (hi : Interior d)
    {f : CNOTFault} (hdf : cnotIncident L d f) {w : CNOTDetector} (hw : ¬ IsClass L w)
    (hwf : cnotIncident L w f) :
    (∃ k, f = linkFault d k ∧ w = mid d k) ∨
    (∃ v, d = tB L v ∧ f = fB L v ∧ (w = (true, v, L - 2) ∨ w = (true, v, L - 1))) := by
  rcases classify L d hd hi f hdf with ⟨k, rfl⟩ | ⟨v, rfl, rfl⟩
  · left; refine ⟨k, rfl, ?_⟩
    rcases (inc_link L hL d hd hi k w).1 hwf with h | h
    · exact absurd (h ▸ hd) hw
    · exact h
  · right; refine ⟨v, rfl, rfl, ?_⟩
    rcases (inc_fB L hL v w).1 hwf with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (by rw [h]; exact hd) hw

theorem nonclass2 {L : ℕ} (hL : 3 ≤ L) (v : ℕ × ℕ) : ¬ IsClass L (true, v, L - 2) := by
  simp [IsClass]; omega

theorem nonclass1 {L : ℕ} (hL : 3 ≤ L) (v : ℕ × ℕ) : ¬ IsClass L (true, v, L - 1) := by
  simp [IsClass]; omega

theorem gate_det {L : ℕ} (hL : 3 ≤ L) (v : ℕ × ℕ) (a : Bool) (t : ℕ)
    (h : (a, v, t) ∈ cnotDetectors L) :
    (true, v, L - 2) ∈ cnotDetectors L ∧ (true, v, L - 1) ∈ cnotDetectors L := by
  obtain ⟨x, y⟩ := v
  simp only [mem_cnotDetectors] at h ⊢; omega

variable {L : ℕ} {D : Finset CNOTDetector} {F : Finset CNOTFault}

theorem getA (H : CoverHyp L D F) (hDdet : ∀ d ∈ D, d ∈ cnotDetectors L)
    (hint : ∀ d ∈ D, Interior d) (v : ℕ × ℕ) (hfB : fB L v ∈ F)
    (hw : (true, v, L - 2) ∈ cnotDetectors L) : fA L v ∈ F ∧ tA L v ∈ D := by
  have hL := H.hL
  obtain ⟨f', hf', hne, hi', d', hd', hid'⟩ :=
    H.partner hDdet hw (nonclass2 hL v) hfB ((inc_fB L hL v _).2 (Or.inl rfl))
  rcases via hL (H.hD d' hd') (hint d' hd') hid' (nonclass2 hL v) hi' with
    ⟨k, rfl, hm⟩ | ⟨v', rfl, rfl, hm⟩
  · obtain ⟨rfl, rfl⟩ := (mid_gate L hL d' (H.hD _ hd') k v).1 hm.symm
    refine ⟨?_, hd'⟩
    obtain ⟨vx, vy⟩ := v
    convert hf' using 1
    simp only [fA, tA, linkFault, Sum.inr.injEq, Prod.mk.injEq, true_and]; omega
  · exfalso; apply hne
    obtain ⟨vx, vy⟩ := v; obtain ⟨wx, wy⟩ := v'
    simp only [Prod.mk.injEq] at hm
    have : vx = wx ∧ vy = wy := by omega
    obtain ⟨rfl, rfl⟩ := this; rfl

theorem getC (H : CoverHyp L D F) (hDdet : ∀ d ∈ D, d ∈ cnotDetectors L)
    (hint : ∀ d ∈ D, Interior d) (v : ℕ × ℕ) (hfB : fB L v ∈ F)
    (hw : (true, v, L - 1) ∈ cnotDetectors L) : fC L v ∈ F ∧ tC L v ∈ D := by
  have hL := H.hL
  obtain ⟨f', hf', hne, hi', d', hd', hid'⟩ :=
    H.partner hDdet hw (nonclass1 hL v) hfB ((inc_fB L hL v _).2 (Or.inr (Or.inl rfl)))
  rcases via hL (H.hD d' hd') (hint d' hd') hid' (nonclass1 hL v) hi' with
    ⟨k, rfl, hm⟩ | ⟨v', rfl, rfl, hm⟩
  · obtain ⟨rfl, rfl⟩ := (mid_gate L hL d' (H.hD _ hd') k v).2 hm.symm
    refine ⟨?_, hd'⟩
    obtain ⟨vx, vy⟩ := v
    exact hf'
  · exfalso; apply hne
    obtain ⟨vx, vy⟩ := v; obtain ⟨wx, wy⟩ := v'
    simp only [Prod.mk.injEq] at hm
    have : vx = wx ∧ vy = wy := by omega
    obtain ⟨rfl, rfl⟩ := this; rfl

theorem structure_thm (H : CoverHyp L D F) (hDdet : ∀ d ∈ D, d ∈ cnotDetectors L)
    (hint : ∀ d ∈ D, Interior d) :
    ∀ d ∈ D, ∀ f ∈ F, cnotIncident L d f → LinkedOrTriple L D F d f := by
  have hL := H.hL
  intro d hd f hf hdf
  have hdc := H.hD d hd
  rcases classify L d hdc (hint d hd) f hdf with ⟨k, rfl⟩ | ⟨v, rfl, rfl⟩
  · have hw : mid d k ∈ cnotDetectors L :=
      mid_det L d hdc (hint d hd) k (hDdet d hd) (H.hF _ hf)
    have hwi : cnotIncident L (mid d k) (linkFault d k) :=
      (inc_link L hL d hdc (hint d hd) k _).2 (Or.inr rfl)
    have hwc : ¬ IsClass L (mid d k) := fun hc =>
      mid_ne d (hint d hd) hdc.2.2.1 k (class_sep L hL _ _ _ hc hdc hwi hdf)
    obtain ⟨f', hf', hne, hi', d', hd', hid'⟩ := H.partner hDdet hw hwc hf hwi
    rcases via hL (H.hD d' hd') (hint d' hd') hid' hwc hi' with
      ⟨k', rfl, hm⟩ | ⟨v, rfl, rfl, hm⟩
    · have hdc' := H.hD d' hd'
      rcases mid_eq d d' ⟨hdc.1, hdc.2.1, hdc.2.2.1⟩ ⟨hdc'.1, hdc'.2.1, hdc'.2.2.1⟩
        (hint d hd) (hint d' hd') k k' hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨k, hd', rfl, hf'⟩
    · have hdB := hDdet _ hd'
      obtain ⟨hw2, hw1⟩ := gate_det hL v false (L - 1) hdB
      rcases hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := (mid_gate L hL d hdc k v).1 hm
        obtain ⟨hfC, htC⟩ := getC H hDdet hint v hf' hw1
        have hfA : linkFault (tA L v) Dir.tp = fA L v := by
          obtain ⟨vx, vy⟩ := v
          simp only [fA, tA, linkFault, Sum.inr.injEq, Prod.mk.injEq, true_and]; omega
        rw [hfA] at hf ⊢
        exact Or.inr ⟨v, Or.inl ⟨rfl, rfl⟩, hd, hd', htC, hf, hf', hfC⟩
      · obtain ⟨rfl, rfl⟩ := (mid_gate L hL d hdc k v).2 hm
        obtain ⟨hfA, htA⟩ := getA H hDdet hint v hf' hw2
        have hfC : linkFault (tC L v) Dir.tm = fC L v := by
          obtain ⟨vx, vy⟩ := v; rfl
        rw [hfC] at hf ⊢
        exact Or.inr ⟨v, Or.inr (Or.inr ⟨rfl, rfl⟩), htA, hd', hd, hfA, hf', hf⟩
  · obtain ⟨hw2, hw1⟩ := gate_det hL v false (L - 1) (hDdet _ hd)
    obtain ⟨hfA, htA⟩ := getA H hDdet hint v hf hw2
    obtain ⟨hfC, htC⟩ := getC H hDdet hint v hf hw1
    exact Or.inr ⟨v, Or.inr (Or.inl ⟨rfl, rfl⟩), htA, hd, htC, hfA, hf, hfC⟩

end QECDecodingHardness.AllThree

end S_Cnot6

section S_Cnot7

namespace QECDecodingHardness.AllThree

open Finset

def InTri (L : ℕ) (T : Set (ℕ × ℕ)) (d : CNOTDetector) : Prop :=
  ∃ v ∈ T, d = tA L v ∨ d = tB L v ∨ d = tC L v

/-- A perfect matching of the link/triple hypergraph on `D`. -/
structure PerfectH (L : ℕ) (D : Finset CNOTDetector) (R : CNOTDetector → CNOTDetector → Prop)
    (T : Set (ℕ × ℕ)) : Prop where
  symm : ∀ d q, R d q → R q d
  link : ∀ d q, R d q → d ∈ D ∧ q ∈ D ∧ ∃ k, q = nbr d k
  tri : ∀ v ∈ T, tA L v ∈ D ∧ tB L v ∈ D ∧ tC L v ∈ D
  uniq : ∀ d q q', R d q → R d q' → q = q'
  cover : ∀ d ∈ D, (∃ q, R d q) ∨ InTri L T d
  excl : ∀ d q, R d q → ¬ InTri L T d

theorem nbr_nbr_opp (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k : Dir) :
    nbr (nbr d k) k.opp = d := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> simp [nbr, Dir.opp] <;> omega

theorem nbr_ne (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k : Dir) : nbr d k ≠ d := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> simp only [nbr, ne_eq, Prod.mk.injEq] <;> omega

theorem linkFault_inj (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k k' : Dir)
    (h : linkFault d k = linkFault d k') : k = k' := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> cases k' <;> simp only [linkFault, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq] at h <;> first | rfl | (exfalso; omega) | simp at h

theorem nbr_opp_unique (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k k' : Dir)
    (h : nbr (nbr d k) k' = d) : k' = k.opp := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> cases k' <;> simp only [nbr, Dir.opp, Prod.mk.injEq, true_and] at h ⊢ <;> omega

theorem mid_nbr_opp (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k : Dir) :
    mid (nbr d k) k.opp = mid d k := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> simp [nbr, mid, Dir.opp] <;> omega

variable {L : ℕ} {D : Finset CNOTDetector} {F : Finset CNOTFault}

/-- Forward: a cover of weight at most `|D|` yields a perfect matching of the hypergraph. -/
theorem perfectH_of_cover (H : CoverHyp L D F) (hDdet : ∀ d ∈ D, d ∈ cnotDetectors L)
    (hint : ∀ d ∈ D, Interior d) :
    PerfectH L D (fun d q => d ∈ D ∧ q ∈ D ∧ ∃ k, q = nbr d k ∧ linkFault d k ∈ F ∧
        linkFault q k.opp ∈ F)
      {v | tA L v ∈ D ∧ tB L v ∈ D ∧ tC L v ∈ D ∧ fA L v ∈ F ∧ fB L v ∈ F ∧ fC L v ∈ F} := by
  have hL := H.hL
  have hone := (H.one hDdet).1
  -- the unique fault at a defect
  have huniq : ∀ d ∈ D, ∀ f₁ ∈ F, ∀ f₂ ∈ F, cnotIncident L d f₁ → cnotIncident L d f₂ →
      f₁ = f₂ := fun d hd f₁ h₁ f₂ h₂ i₁ i₂ => unique_at L F d (hone d hd) h₁ h₂ i₁ i₂
  have hlinc : ∀ d ∈ D, ∀ k, cnotIncident L d (linkFault d k) := fun d hd k =>
    (inc_link L hL d (H.hD d hd) (hint d hd) k d).2 (Or.inl rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro d q ⟨hd, hq, k, rfl, h1, h2⟩
    refine ⟨hq, hd, k.opp, (nbr_nbr_opp d (hint d hd) (H.hD d hd).2.2.1 k).symm, h2, ?_⟩
    cases k <;> exact h1
  · rintro d q ⟨hd, hq, k, rfl, -, -⟩; exact ⟨hd, hq, k, rfl⟩
  · rintro v ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
  · rintro d q q' ⟨hd, -, k, rfl, h1, -⟩ ⟨-, -, k', rfl, h1', -⟩
    have := huniq d hd _ h1 _ h1' (hlinc d hd k) (hlinc d hd k')
    rw [linkFault_inj d (hint d hd) (H.hD d hd).2.2.1 k k' this]
  · intro d hd
    obtain ⟨f, hf, hdf⟩ : ∃ f ∈ F, cnotIncident L d f := by
      have := hone d hd
      obtain ⟨f, hf⟩ := card_pos.1 (by omega : 0 < (F.filter (fun f => cnotIncident L d f)).card)
      exact ⟨f, (mem_filter.1 hf).1, (mem_filter.1 hf).2⟩
    rcases structure_thm H hDdet hint d hd f hf hdf with ⟨k, hk, rfl, hk'⟩ | ⟨v, hv, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨_, hd, hk, k, rfl, hf, hk'⟩
    · refine Or.inr ⟨v, ⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
      rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rintro d q ⟨hd, hq, k, rfl, h1, -⟩ ⟨v, ⟨-, -, -, hA, hB, hC⟩, hv⟩
    obtain ⟨vx, vy⟩ := v
    rcases hv with rfl | rfl | rfl
    · have hi : cnotIncident L (tA L (vx, vy)) (fA L (vx, vy)) := by
        simp only [tA, fA, inc_meas]; left; simp; omega
      have := huniq _ hd _ h1 _ hA (hlinc _ hd k) hi
      have hk : k = .tp := by
        cases k <;> first | rfl | (simp [linkFault, tA, fA] at this <;> omega)
      subst hk
      apply nonclass1 hL (vx, vy)
      have := H.hD _ hq
      simpa [nbr, tA, show L - 3 + 2 = L - 1 by omega] using this
    · have := huniq _ hd _ h1 _ hB (hlinc _ hd k) ((inc_fB L hL _ _).2 (Or.inr (Or.inr rfl)))
      cases k <;> simp [linkFault, tB, fB] at this
    · have := huniq _ hd _ h1 _ hC (hlinc _ hd k) ((inc_link L hL _ (H.hD _ hd) (hint _ hd) .tm _).2 (Or.inl rfl))
      have hk : k = .tm := by
        cases k <;> first | rfl | (simp [linkFault, tC, fC] at this <;> omega)
      subst hk
      apply nonclass2 hL (vx, vy)
      have := H.hD _ hq
      simpa [nbr, tC] using this

end QECDecodingHardness.AllThree

end S_Cnot7

section S_Cnot8

namespace QECDecodingHardness.AllThree

open Finset

theorem even_card_of_involution {α : Type} [DecidableEq α] (ι : α → α) :
    ∀ s : Finset α, (∀ x ∈ s, ι x ∈ s) → (∀ x ∈ s, ι x ≠ x) → (∀ x ∈ s, ι (ι x) = x) →
      Even s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro h1 h2 h3
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set s' := (s.erase x).erase (ι x) with hs'
      have hιx : ι x ∈ s.erase x := mem_erase.2 ⟨h2 x hx, h1 x hx⟩
      have hc : s.card = s'.card + 2 := by
        rw [hs', card_erase_of_mem hιx, card_erase_of_mem hx]
        have : 2 ≤ s.card := by
          have : ({x, ι x} : Finset α) ⊆ s := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl; exact hx; exact h1 x hx
          have h := card_le_card this
          rw [card_pair (h2 x hx).symm] at h; exact h
        omega
      have hsub : s' ⊂ s := by
        refine ⟨fun y hy => mem_of_mem_erase (mem_of_mem_erase hy), fun h => ?_⟩
        have := h hx; simp [hs'] at this
      have hmem : ∀ y ∈ s', y ∈ s ∧ y ≠ x ∧ y ≠ ι x := by
        intro y hy; simp only [hs', mem_erase] at hy; exact ⟨hy.2.2, hy.2.1, hy.1⟩
      have := ih s' hsub
        (fun y hy => by
          obtain ⟨hy, hyx, hyι⟩ := hmem y hy
          simp only [hs', mem_erase]
          refine ⟨fun h => hyx ?_, fun h => hyι ?_, h1 y hy⟩
          · rw [← h3 y hy, h, h3 x hx]
          · rw [← h3 y hy, h])
        (fun y hy => h2 y (hmem y hy).1) (fun y hy => h3 y (hmem y hy).1)
      rw [hc]; exact this.add even_two

end QECDecodingHardness.AllThree

namespace QECDecodingHardness.AllThree

open Finset

theorem nbr_inj (d : CNOTDetector) (hi : Interior d) (h2 : 2 ≤ d.2.1.1) (k k' : Dir)
    (h : nbr d k = nbr d k') : k = k' := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [Interior] at hi h2
  cases k <;> cases k' <;> simp only [nbr, Prod.mk.injEq, true_and] at h <;>
    first | rfl | (exfalso; omega)

theorem inc_fA (L : ℕ) (hL : 3 ≤ L) (v : ℕ × ℕ) (δ : CNOTDetector) :
    cnotIncident L δ (fA L v) ↔ δ = tA L v ∨ δ = (true, v, L - 2) := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := δ
  simp only [fA, tA, inc_meas, Prod.mk.injEq]
  cases a' <;> simp <;> omega

theorem inc_fC (L : ℕ) (hL : 3 ≤ L) (v : ℕ × ℕ) (δ : CNOTDetector) :
    cnotIncident L δ (fC L v) ↔ δ = (true, v, L - 1) ∨ δ = tC L v := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := δ
  simp only [fC, tC, inc_meas, Prod.mk.injEq]
  cases a' <;> simp <;> omega

instance instDecEqCNOTFault : DecidableEq CNOTFault :=
  inferInstanceAs (DecidableEq ((Bool × (Bool × (ℕ × ℕ)) × ℕ) ⊕ (Bool × (ℕ × ℕ) × ℕ)))

def triFault (L : ℕ) (d : CNOTDetector) : CNOTFault :=
  if d.1 = false then fB L d.2.1 else if d.2.2 = L - 3 then fA L d.2.1 else fC L d.2.1

def triPartner (L : ℕ) (δ d : CNOTDetector) : CNOTDetector :=
  if d.1 = false then (if δ = (true, d.2.1, L - 2) then tA L d.2.1 else tC L d.2.1)
  else tB L d.2.1

open Classical in
noncomputable def phi (R : CNOTDetector → CNOTDetector → Prop) (L : ℕ) (d : CNOTDetector) :
    CNOTFault :=
  if h : ∃ k, R d (nbr d k) then linkFault d (Classical.choose h) else triFault L d

open Classical in
noncomputable def iota (R : CNOTDetector → CNOTDetector → Prop) (L : ℕ) (δ d : CNOTDetector) :
    CNOTDetector :=
  if h : ∃ q, R d q then Classical.choose h else triPartner L δ d

section Backward

variable {L : ℕ} {D : Finset CNOTDetector} {R : CNOTDetector → CNOTDetector → Prop}
  {T : Set (ℕ × ℕ)}

structure BackHyp (L : ℕ) (D : Finset CNOTDetector) (R : CNOTDetector → CNOTDetector → Prop)
    (T : Set (ℕ × ℕ)) : Prop where
  hL : 3 ≤ L
  hc : ∀ d ∈ D, IsClass L d
  hi : ∀ d ∈ D, Interior d
  hdet : ∀ d ∈ D, d ∈ cnotDetectors L
  P : PerfectH L D R T

theorem BackHyp.phi_link (B : BackHyp L D R T) {d : CNOTDetector} (hd : d ∈ D) {k : Dir}
    (hk : R d (nbr d k)) : phi R L d = linkFault d k := by
  have h : ∃ k, R d (nbr d k) := ⟨k, hk⟩
  unfold phi; rw [dif_pos h]
  congr 1
  apply nbr_inj d (B.hi d hd) (B.hc d hd).2.2.1
  exact B.P.uniq d _ _ (Classical.choose_spec h) hk

theorem BackHyp.linked (B : BackHyp L D R T) {d q : CNOTDetector} (h : R d q) :
    ∃ k, q = nbr d k ∧ phi R L d = linkFault d k := by
  obtain ⟨hd, -, k, rfl⟩ := B.P.link d q h
  exact ⟨k, rfl, B.phi_link hd h⟩

theorem BackHyp.phi_tri (B : BackHyp L D R T) {v : ℕ × ℕ} (hv : v ∈ T) :
    phi R L (tA L v) = fA L v ∧ phi R L (tB L v) = fB L v ∧ phi R L (tC L v) = fC L v := by
  have hL := B.hL
  have hn : ∀ d, InTri L T d → ¬ ∃ k, R d (nbr d k) := fun d hd ⟨k, hk⟩ =>
    B.P.excl d _ hk hd
  obtain ⟨vx, vy⟩ := v
  refine ⟨?_, ?_, ?_⟩
  · unfold phi; rw [dif_neg (hn _ ⟨_, hv, Or.inl rfl⟩)]; simp [triFault, tA]
  · unfold phi; rw [dif_neg (hn _ ⟨_, hv, Or.inr (Or.inl rfl)⟩)]; simp [triFault, tB]
  · unfold phi; rw [dif_neg (hn _ ⟨_, hv, Or.inr (Or.inr rfl)⟩)]
    have : L ≠ L - 3 := by omega
    simp [triFault, tC, this]

theorem link_mem (d : CNOTDetector) (hc : IsClass L d) (hi : Interior d) (k : Dir)
    (h1 : d ∈ cnotDetectors L) (h2 : nbr d k ∈ cnotDetectors L) : linkFault d k ∈ cnotFaults L := by
  obtain ⟨a, ⟨x, y⟩, t⟩ := d
  simp only [IsClass, Interior] at hc hi
  cases k <;> simp only [nbr, linkFault, mem_cnotDetectors, mem_cnotFaults_data,
    mem_cnotFaults_meas] at h1 h2 ⊢ <;> first | omega | (simp <;> omega)

theorem tri_mem (hL : 3 ≤ L) (v : ℕ × ℕ) (h : tA L v ∈ cnotDetectors L) :
    fA L v ∈ cnotFaults L ∧ fB L v ∈ cnotFaults L ∧ fC L v ∈ cnotFaults L := by
  obtain ⟨x, y⟩ := v
  simp only [tA, fA, fB, fC, mem_cnotDetectors, mem_cnotFaults_meas] at h ⊢; omega

theorem BackHyp.phi_mem (B : BackHyp L D R T) {d : CNOTDetector} (hd : d ∈ D) :
    phi R L d ∈ cnotFaults L ∧ cnotIncident L d (phi R L d) := by
  have hL := B.hL
  rcases B.P.cover d hd with ⟨q, hq⟩ | ⟨v, hv, hdv⟩
  · obtain ⟨k, rfl, he⟩ := B.linked hq
    rw [he]
    exact ⟨link_mem d (B.hc d hd) (B.hi d hd) k (B.hdet d hd) (B.hdet _ (B.P.link _ _ hq).2.1),
      (inc_link L hL d (B.hc d hd) (B.hi d hd) k d).2 (Or.inl rfl)⟩
  · obtain ⟨hA, hB, hC⟩ := B.phi_tri hv
    obtain ⟨mA, mB, mC⟩ := tri_mem hL v (B.hdet _ (B.P.tri v hv).1)
    rcases hdv with rfl | rfl | rfl
    · exact ⟨hA ▸ mA, hA ▸ (inc_fA L hL v _).2 (Or.inl rfl)⟩
    · exact ⟨hB ▸ mB, hB ▸ (inc_fB L hL v _).2 (Or.inr (Or.inr rfl))⟩
    · exact ⟨hC ▸ mC, hC ▸ (inc_fC L hL v _).2 (Or.inr rfl)⟩

theorem BackHyp.not_linked (B : BackHyp L D R T) {v : ℕ × ℕ} (hv : v ∈ T) :
    (¬ ∃ q, R (tA L v) q) ∧ (¬ ∃ q, R (tB L v) q) ∧ (¬ ∃ q, R (tC L v) q) :=
  ⟨fun ⟨q, h⟩ => B.P.excl _ q h ⟨v, hv, Or.inl rfl⟩,
   fun ⟨q, h⟩ => B.P.excl _ q h ⟨v, hv, Or.inr (Or.inl rfl)⟩,
   fun ⟨q, h⟩ => B.P.excl _ q h ⟨v, hv, Or.inr (Or.inr rfl)⟩⟩

theorem BackHyp.iota_spec (B : BackHyp L D R T) {δ : CNOTDetector} (hδ : δ ∉ D)
    {d : CNOTDetector} (hd : d ∈ D) (hi : cnotIncident L δ (phi R L d)) :
    (iota R L δ d ∈ D ∧ cnotIncident L δ (phi R L (iota R L δ d))) ∧
      iota R L δ d ≠ d ∧ iota R L δ (iota R L δ d) = d := by
  have hL := B.hL
  rcases B.P.cover d hd with hq | ⟨v, hv, hdv⟩
  · have hι : iota R L δ d = Classical.choose hq := by unfold iota; rw [dif_pos hq]
    have hR := Classical.choose_spec hq
    set q := Classical.choose hq
    obtain ⟨k, hqk, he⟩ := B.linked hR
    have hqD := (B.P.link _ _ hR).2.1
    rw [he] at hi
    have hδm : δ = mid d k := by
      rcases (inc_link L hL d (B.hc d hd) (B.hi d hd) k δ).1 hi with h | h
      · exact absurd (h ▸ hd) hδ
      · exact h
    have hRq := B.P.symm _ _ hR
    obtain ⟨k', hdk', he'⟩ := B.linked hRq
    have hk' : k' = k.opp := by
      apply nbr_opp_unique d (B.hi d hd) (B.hc d hd).2.2.1
      rw [← hqk]; exact hdk'.symm
    subst hk'
    refine ⟨⟨hι ▸ hqD, ?_⟩, ?_, ?_⟩
    · rw [hι, he']
      apply (inc_link L hL q (B.hc q hqD) (B.hi q hqD) k.opp δ).2 (Or.inr ?_)
      rw [hδm, hqk, mid_nbr_opp d (B.hi d hd) (B.hc d hd).2.2.1 k]
    · rw [hι, hqk]; exact nbr_ne d (B.hi d hd) (B.hc d hd).2.2.1 k
    · rw [hι]
      have hq' : ∃ q', R q q' := ⟨d, hRq⟩
      unfold iota; rw [dif_pos hq']
      exact B.P.uniq q _ _ (Classical.choose_spec hq') hRq
  · obtain ⟨nA, nB, nC⟩ := B.not_linked hv
    obtain ⟨hA, hB, hC⟩ := B.phi_tri hv
    obtain ⟨dA, dB, dC⟩ := B.P.tri v hv
    have iA : iota R L δ (tA L v) = triPartner L δ (tA L v) := by unfold iota; rw [dif_neg nA]
    have iB : iota R L δ (tB L v) = triPartner L δ (tB L v) := by unfold iota; rw [dif_neg nB]
    have iC : iota R L δ (tC L v) = triPartner L δ (tC L v) := by unfold iota; rw [dif_neg nC]
    have pA : triPartner L δ (tA L v) = tB L v := by simp [triPartner, tA, tB]
    have pC : triPartner L δ (tC L v) = tB L v := by simp [triPartner, tC, tB]
    have pB : triPartner L δ (tB L v) =
        if δ = (true, v, L - 2) then tA L v else tC L v := by
      unfold triPartner; exact if_pos rfl
    have neAB : tA L v ≠ tB L v := by simp [tA, tB]
    have neCB : tC L v ≠ tB L v := by simp [tC, tB]
    have neAC : tA L v ≠ tC L v := by simp [tA, tC]; omega
    have h21 : (true, v, L - 2) ≠ (true, v, L - 1) := by simp; omega
    rcases hdv with rfl | rfl | rfl
    · rw [hA, inc_fA L hL] at hi
      rcases hi with h | h
      · exact absurd (h ▸ hd) hδ
      · rw [iA, pA, iB, pB, if_pos h]
        refine ⟨⟨dB, ?_⟩, neAB.symm, rfl⟩
        rw [hB, inc_fB L hL]; exact Or.inl h
    · rw [hB, inc_fB L hL] at hi
      rcases hi with h | h | h
      · rw [iB, pB, if_pos h, iA, pA]
        refine ⟨⟨dA, ?_⟩, neAB, rfl⟩
        rw [hA, inc_fA L hL]; exact Or.inr h
      · have hn : ¬ δ = (true, v, L - 2) := fun h' => h21 (h'.symm.trans h)
        rw [iB, pB, if_neg hn, iC, pC]
        refine ⟨⟨dC, ?_⟩, neCB, rfl⟩
        rw [hC, inc_fC L hL]; exact Or.inl h
      · exact absurd (h ▸ hd) hδ
    · rw [hC, inc_fC L hL] at hi
      rcases hi with h | h
      · have hn : ¬ δ = (true, v, L - 2) := fun h' => h21 (h'.symm.trans h)
        rw [iC, pC, iB, pB, if_neg hn]
        refine ⟨⟨dB, ?_⟩, neCB.symm, rfl⟩
        rw [hB, inc_fB L hL]; exact Or.inr (Or.inl h)
      · exact absurd (h ▸ hd) hδ

theorem BackHyp.cover (B : BackHyp L D R T) :
    (∀ f ∈ D.image (phi R L), f ∈ cnotFaults L) ∧ (D.image (phi R L)).card ≤ D.card ∧
      ∀ δ ∈ cnotDetectors L, incSum L (D.image (phi R L)) δ = if δ ∈ D then 1 else 0 := by
  classical
  have hL := B.hL
  refine ⟨?_, card_image_le, ?_⟩
  · intro f hf
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hf
    exact (B.phi_mem hd).1
  intro δ _
  have hinj : Set.InjOn (phi R L) D := by
    intro d₁ h₁ d₂ h₂ he
    have i₁ := (B.phi_mem h₁).2
    have i₂ := (B.phi_mem h₂).2
    rw [he] at i₁
    exact class_sep L hL _ _ _ (B.hc _ h₁) (B.hc _ h₂) i₁ i₂
  have hsum : incSum L (D.image (phi R L)) δ =
      ((D.filter (fun d => cnotIncident L δ (phi R L d))).card : Bit) := by
    unfold incSum
    rw [sum_image (fun x hx y hy h => hinj hx hy h), sum_boole]
  rw [hsum]
  by_cases hδ : δ ∈ D
  · rw [if_pos hδ]
    have : D.filter (fun d => cnotIncident L δ (phi R L d)) = {δ} := by
      ext d
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hd, hi⟩
        exact (class_sep L hL _ _ _ (B.hc _ hd) (B.hc _ hδ) (B.phi_mem hd).2 hi)
      · rintro rfl; exact ⟨hδ, (B.phi_mem hδ).2⟩
    rw [this, card_singleton, Nat.cast_one]
  · rw [if_neg hδ, ZMod.natCast_eq_zero_iff_even]
    apply even_card_of_involution (iota R L δ)
    · intro d hd
      rw [mem_filter] at hd ⊢
      exact (B.iota_spec hδ hd.1 hd.2).1
    · intro d hd
      rw [mem_filter] at hd
      exact (B.iota_spec hδ hd.1 hd.2).2.1
    · intro d hd
      rw [mem_filter] at hd
      exact (B.iota_spec hδ hd.1 hd.2).2.2

end Backward

end QECDecodingHardness.AllThree

end S_Cnot8

section S_Nodup

namespace QECDecodingHardness.AllThree

theorem nodup_flatMap_tag {α β : Type} (l : List α) (f : α → List β) (tag : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (ht : ∀ a ∈ l, ∀ b ∈ f a, tag b = a) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.pairwise_of_forall_ne (fun a ha a' ha' hne => ?_)⟩
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro b h1 h2
  exact hne ((ht a ha b h1).symm.trans (ht a' ha' b h2))

theorem nodup_append_tag {β γ : Type} (l₁ l₂ : List β) (tag : β → γ) (c₁ c₂ : γ) (hc : c₁ ≠ c₂)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (t1 : ∀ b ∈ l₁, tag b = c₁) (t2 : ∀ b ∈ l₂, tag b = c₂) :
    (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun a ha b hb hab => hc ?_⟩
  subst hab; exact (t1 a ha).symm.trans (t2 a hb)

theorem nodup_map_range {β : Type} (m : ℕ) (g : ℕ → β) (hg : Function.Injective g) :
    ((List.range m).map g).Nodup := (List.nodup_range).map hg

theorem surfaceQubits_nodup (L : ℕ) : (surfaceQubits L).Nodup := by
  unfold surfaceQubits
  apply nodup_append_tag _ _ (fun b : SquareEdge => b.1) false true (by decide)
  · apply nodup_flatMap_tag _ _ (fun b : SquareEdge => b.2.1) List.nodup_range
    · intro x _; exact nodup_map_range _ _ (fun a b h => by simpa using h)
    · intro x _ b hb; simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl
  · apply nodup_flatMap_tag _ _ (fun b : SquareEdge => b.2.1) List.nodup_range
    · intro x _; split_ifs
      · exact nodup_map_range _ _ (fun a b h => by simpa using h)
      · exact List.nodup_nil
    · intro x _ b hb; split_ifs at hb
      · simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl
      · simp at hb
  · intro b hb; simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨x, -, y, -, rfl⟩ := hb; rfl
  · intro b hb; simp only [List.mem_flatMap] at hb
    obtain ⟨x, -, hb⟩ := hb
    split_ifs at hb
    · simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl
    · simp at hb

theorem surfaceXChecks_nodup (L : ℕ) : (surfaceXChecks L).Nodup := by
  unfold surfaceXChecks squareVertices
  apply List.Nodup.filter
  apply nodup_flatMap_tag _ _ (fun b : SquareVertex => b.1) List.nodup_range
  · intro x _; exact nodup_map_range _ _ (fun a b h => by simpa using h)
  · intro x _ b hb; simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl

def fPatch : CNOTFault → Bool
  | .inl (a, _, _) => a
  | .inr (a, _, _) => a
def fKind : CNOTFault → Bool
  | .inl _ => false
  | .inr _ => true
def fEdge : CNOTFault → SquareEdge
  | .inl (_, e, _) => e
  | .inr _ => (false, (0, 0))
def fVert : CNOTFault → SquareVertex
  | .inl _ => (0, 0)
  | .inr (_, v, _) => v

theorem cnotFaults_nodup (L : ℕ) : (cnotFaults L).Nodup := by
  unfold cnotFaults
  apply nodup_flatMap_tag _ _ fPatch (by decide)
  · intro a _
    apply nodup_append_tag _ _ fKind false true (by decide)
    · apply nodup_flatMap_tag _ _ fEdge (surfaceQubits_nodup L)
      · intro x _; exact nodup_map_range _ _ (fun u v h => by simpa using h)
      · intro x _ b hb; simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl
    · apply nodup_flatMap_tag _ _ fVert (surfaceXChecks_nodup L)
      · intro x _; exact nodup_map_range _ _ (fun u v h => by simpa using h)
      · intro x _ b hb; simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl
    · intro b hb; simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨x, -, y, -, rfl⟩ := hb; rfl
    · intro b hb; simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨x, -, y, -, rfl⟩ := hb; rfl
  · intro a _ b hb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hb
    rcases hb with ⟨x, -, y, -, rfl⟩ | ⟨x, -, y, -, rfl⟩ <;> rfl

theorem cnotDetectors_nodup (L : ℕ) : (cnotDetectors L).Nodup := by
  unfold cnotDetectors
  apply nodup_flatMap_tag _ _ (fun d : CNOTDetector => d.1) (by decide)
  · intro a _
    apply nodup_flatMap_tag _ _ (fun d : CNOTDetector => d.2.1) (surfaceXChecks_nodup L)
    · intro x _; exact nodup_map_range _ _ (fun u v h => by simpa using h)
    · intro x _ b hb; simp only [List.mem_map] at hb; obtain ⟨y, -, rfl⟩ := hb; rfl
  · intro a _ b hb
    simp only [List.mem_flatMap, List.mem_map] at hb
    obtain ⟨x, -, y, -, rfl⟩ := hb; rfl

end QECDecodingHardness.AllThree

end S_Nodup

section S_ZBridge

namespace QECDecodingHardness.AllThree

open Finset

theorem bit_ne_one {b : Bit} (h : b ≠ 1) : b = 0 := by
  revert b h; decide

/-- error supported on a set `F` of `Q`-labels (Z part only). -/
noncomputable def zErrorOf {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hz : C → Q → Bit) (F : Finset Q) :
    Error (systemOfLists qs cs false (fun _ _ => 0) hz) :=
  fun q => (0, if qs.get q ∈ F then 1 else 0)

theorem sum_image_get {Q : Type} [DecidableEq Q] {M : Type} [AddCommMonoid M]
    (qs : List Q) (hq : qs.Nodup) (G : Finset (Fin qs.length)) (φ : Q → M) :
    ∑ f ∈ G.image (fun q => qs.get q), φ f = ∑ q ∈ G, φ (qs.get q) :=
  sum_image (fun _ _ _ _ h => (List.Nodup.get_inj_iff hq).1 h)

theorem errorWeight_sol {Q C : Type} (qs : List Q) (cs : List C) (ax : Bool)
    (hx hz : C → Q → Bit) (e : Fin qs.length → LocalFault) :
    errorWeight (S := systemOfLists qs cs ax hx hz) e =
      (univ.filter (fun q : Fin qs.length => e q ≠ 0)).card := rfl

theorem zonly_exists_iff {Q C : Type} [DecidableEq Q] (qs : List Q) (cs : List C)
    (hq : qs.Nodup) (hz : C → Q → Bit) (σ : Fin cs.length → Bit) (w : ℕ) :
    (∃ e : Error (systemOfLists qs cs false (fun _ _ => 0) hz),
        Allowed _ e ∧ syndrome _ e = σ ∧ errorWeight e ≤ w) ↔
    (∃ F : Finset Q, (∀ f ∈ F, f ∈ qs) ∧ F.card ≤ w ∧
        ∀ c : Fin cs.length, (∑ f ∈ F, hz (cs.get c) f) = σ c) := by
  have hinj : Function.Injective (fun q : Fin qs.length => qs.get q) := by
    intro a b h; exact (List.Nodup.get_inj_iff hq).1 h
  constructor
  · rintro ⟨e, he, hs, hw⟩
    have hx : ∀ q : Fin qs.length, (e q).1 = 0 := by
      rcases he with h | h
      · simp [systemOfLists] at h
      · exact h
    let G : Finset (Fin qs.length) := univ.filter (fun q => (e q).2 = 1)
    refine ⟨G.image (fun q => qs.get q), ?_, ?_, ?_⟩
    · intro f hf
      obtain ⟨q, -, rfl⟩ := mem_image.1 hf
      exact List.get_mem _ _
    · rw [card_image_of_injective _ hinj]
      let e' : Fin qs.length → LocalFault := e
      have hw2 : (univ.filter (fun q : Fin qs.length => e' q ≠ 0)).card ≤ w := hw
      refine le_trans (card_le_card ?_) hw2
      intro q hq'
      simp only [G, mem_filter, mem_univ, true_and] at hq'
      have : e q ≠ 0 := by intro h0; rw [h0] at hq'; simp at hq'
      exact mem_filter.2 ⟨mem_univ _, this⟩
    · intro c
      rw [← hs, sum_image_get qs hq]
      have key : ∀ q : Fin qs.length,
          (0 * (e q).1 + hz (cs.get c) (qs.get q) * (e q).2) =
            if q ∈ G then hz (cs.get c) (qs.get q) else 0 := by
        intro q
        simp only [G, mem_filter, mem_univ, true_and, zero_mul, zero_add]
        split_ifs with h
        · rw [h, mul_one]
        · rw [bit_ne_one h, mul_zero]
      change _ = ∑ q : Fin qs.length, (0 * (e q).1 + hz (cs.get c) (qs.get q) * (e q).2)
      simp_rw [key]
      rw [sum_ite_mem, univ_inter]
  · rintro ⟨F, hF, hw, hs⟩
    let G : Finset (Fin qs.length) := univ.filter (fun q => qs.get q ∈ F)
    have hGF : G.image (fun q => qs.get q) = F := by
      ext f; constructor
      · intro h; obtain ⟨q, hq', rfl⟩ := mem_image.1 h; simpa [G] using hq'
      · intro h
        obtain ⟨q, hq'⟩ := List.get_of_mem (hF f h)
        exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq' ▸ h⟩, hq'⟩
    refine ⟨zErrorOf qs cs hz F, Or.inr (fun q => rfl), ?_, ?_⟩
    · funext c
      rw [← hs c, show (∑ f ∈ F, hz (cs.get c) f) = ∑ q ∈ G, hz (cs.get c) (qs.get q) by
        rw [← sum_image_get qs hq, hGF]]
      change ∑ q : Fin qs.length, (0 * (0 : Bit) +
        hz (cs.get c) (qs.get q) * (if qs.get q ∈ F then 1 else 0)) = _
      simp only [mul_zero, zero_add, mul_ite, mul_one]
      rw [← sum_filter]
    · refine le_trans ?_ hw
      have h1 : errorWeight (zErrorOf qs cs hz F) ≤ G.card := by
        let e' : Fin qs.length → LocalFault := zErrorOf qs cs hz F
        show (univ.filter (fun q : Fin qs.length => e' q ≠ 0)).card ≤ G.card
        apply card_le_card
        intro q hq'
        have hq'' : zErrorOf qs cs hz F q ≠ 0 := (mem_filter.1 hq').2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_contra h; apply hq''
        show ((0 : Bit), if qs.get q ∈ F then (1 : Bit) else 0) = 0
        rw [if_neg h]; rfl
      refine le_trans h1 ?_
      rw [← card_image_of_injective G hinj, hGF]

end QECDecodingHardness.AllThree

end S_ZBridge

section S_Cnot9

namespace QECDecodingHardness.AllThree

open Finset

open Classical in
noncomputable def cnotSyn (L : ℕ) (D : Finset CNOTDetector) : Fin (cnotDetectors L).length → Bit :=
  fun c => if (cnotDetectors L).get c ∈ D then 1 else 0

theorem tcnot_bridge (L : ℕ) (hL : 3 ≤ L) (D : Finset CNOTDetector)
    (hD : ∀ d ∈ D, IsClass L d ∧ Interior d ∧ d ∈ cnotDetectors L) :
    (∃ e : Error (transversalCNOTZ L), Allowed _ e ∧ syndrome _ e = cnotSyn L D ∧
        errorWeight e ≤ D.card) ↔
      ∃ (R : CNOTDetector → CNOTDetector → Prop) (T : Set (ℕ × ℕ)), PerfectH L D R T := by
  classical
  unfold transversalCNOTZ
  rw [zonly_exists_iff _ _ (cnotFaults_nodup L)]
  constructor
  · rintro ⟨F, hF, hcard, hsum⟩
    have hpar : ∀ δ ∈ cnotDetectors L, incSum L F δ = if δ ∈ D then 1 else 0 := by
      intro δ hδ
      obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hδ
      have := hsum c
      simp only [cnotSyn] at this
      rw [← this]; rfl
    have H : CoverHyp L D F := ⟨hL, fun d hd => (hD d hd).1, hF, hcard, hpar⟩
    exact ⟨_, _, perfectH_of_cover H (fun d hd => (hD d hd).2.2) (fun d hd => (hD d hd).2.1)⟩
  · rintro ⟨R, T, P⟩
    have B : BackHyp L D R T := ⟨hL, fun d hd => (hD d hd).1, fun d hd => (hD d hd).2.1,
      fun d hd => (hD d hd).2.2, P⟩
    obtain ⟨h1, h2, h3⟩ := B.cover
    refine ⟨_, h1, h2, fun c => ?_⟩
    have := h3 ((cnotDetectors L).get c) (List.get_mem _ c)
    simp only [cnotSyn]
    rw [← this]; rfl

end QECDecodingHardness.AllThree

end S_Cnot9

section S_Path

namespace QECDecodingHardness.AllThree

def One3 (a b c : Prop) : Prop := (a ∧ ¬b ∧ ¬c) ∨ (¬a ∧ b ∧ ¬c) ∨ (¬a ∧ ¬b ∧ c)

/-- On a path with an odd number of vertices whose externally matched vertices sit at even
positions, exactly one vertex is matched externally. `m j`: `j` is matched to `j+1`. -/
theorem path_parity_odd (M : ℕ) (hM : M % 2 = 1) (m x : ℕ → Prop)
    (h : ∀ j < M, One3 (j ≠ 0 ∧ m (j - 1)) (j + 1 < M ∧ m j) (x j))
    (hx : ∀ j < M, x j → j % 2 = 0) : ∃ j, j < M ∧ x j ∧ ∀ j', j' < M → x j' → j' = j := by
  have inv : ∀ j, j < M →
      ((j + 1 < M ∧ m j) ↔ (j % 2 = 0 ↔ ∀ i ≤ j, ¬ x i)) ∧
      (∀ i₁ ≤ j, ∀ i₂ ≤ j, x i₁ → x i₂ → i₁ = i₂) := by
    intro j
    induction j with
    | zero =>
      intro h0
      have := h 0 h0
      simp only [One3, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and,
        and_true, false_or] at this
      refine ⟨?_, ?_⟩
      · simp only [Nat.zero_mod, true_iff, nonpos_iff_eq_zero, forall_eq]
        tauto
      · intro i₁ h₁ i₂ h₂ _ _; omega
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs := h (j + 1) hj
      simp only [One3, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and,
        Nat.add_sub_cancel, not_true_eq_false, false_and, false_or] at hs
      have hjj : j + 1 < M := hj
      simp only [hjj, true_and] at ih1
      have hle : ∀ i, i ≤ j + 1 ↔ i ≤ j ∨ i = j + 1 := fun i => by omega
      by_cases hpar : (j + 1) % 2 = 0
      · -- j odd
        have hjo : j % 2 = 1 := by omega
        simp only [hjo, one_ne_zero, false_iff, not_forall, not_not] at ih1
        by_cases hxx : x (j + 1)
        · have hnm : ¬ m j := by tauto
          have hnone : ∀ i ≤ j, ¬ x i := by
            intro i hi hxi; exact hnm (ih1.2 ⟨i, hi, hxi⟩)
          refine ⟨?_, ?_⟩
          · simp only [hpar, true_iff]
            constructor
            · rintro ⟨hlt, hm⟩; tauto
            · intro hall; exact absurd hxx (hall (j + 1) le_rfl)
          · intro i₁ h₁ i₂ h₂ x₁ x₂
            rcases (hle i₁).1 h₁ with h₁ | rfl <;> rcases (hle i₂).1 h₂ with h₂ | rfl
            · exact ih2 i₁ h₁ i₂ h₂ x₁ x₂
            · exact absurd x₁ (hnone i₁ h₁)
            · exact absurd x₂ (hnone i₂ h₂)
            · rfl
        · refine ⟨?_, ?_⟩
          · simp only [hpar, true_iff]
            constructor
            · rintro ⟨hlt, hm⟩ i hi hxi
              rcases (hle i).1 hi with hi | rfl
              · have := ih1.2 ⟨i, hi, hxi⟩; tauto
              · exact hxx hxi
            · intro hall
              have hnm : ¬ m j := fun hm => by
                obtain ⟨i, hi, hxi⟩ := ih1.1 hm
                exact hall i (by omega) hxi
              tauto
          · intro i₁ h₁ i₂ h₂ x₁ x₂
            rcases (hle i₁).1 h₁ with h₁ | rfl <;> rcases (hle i₂).1 h₂ with h₂ | rfl
            · exact ih2 i₁ h₁ i₂ h₂ x₁ x₂
            · exact absurd x₂ hxx
            · exact absurd x₁ hxx
            · rfl
      · -- j even, j+1 odd: no external at j+1
        have hjo : j % 2 = 0 := by omega
        have hxx : ¬ x (j + 1) := fun hx' => hpar (hx _ hj hx')
        simp only [hjo, true_iff] at ih1
        refine ⟨?_, ?_⟩
        · simp only [hpar, false_iff, not_forall, not_not]
          constructor
          · rintro ⟨hlt, hm⟩
            by_contra hnone
            push Not at hnone
            have : m j := ih1.2 (fun i hi => hnone i (by omega))
            tauto
          · rintro ⟨i, hi, hxi⟩
            rcases (hle i).1 hi with hi | rfl
            · have hnm : ¬ m j := fun hm => ih1.1 hm i hi hxi
              tauto
            · exact absurd hxi hxx
        · intro i₁ h₁ i₂ h₂ x₁ x₂
          rcases (hle i₁).1 h₁ with h₁ | rfl <;> rcases (hle i₂).1 h₂ with h₂ | rfl
          · exact ih2 i₁ h₁ i₂ h₂ x₁ x₂
          · exact absurd x₂ hxx
          · exact absurd x₁ hxx
          · rfl
  have hM0 : 0 < M := by omega
  obtain ⟨h1, h2⟩ := inv (M - 1) (by omega)
  have hev : (M - 1) % 2 = 0 := by omega
  simp only [show ¬ (M - 1 + 1 < M) by omega, false_and, false_iff, hev, true_iff,
    not_forall, not_not] at h1
  obtain ⟨i, hi, hxi⟩ := h1
  exact ⟨i, by omega, hxi, fun j' hj' hxj' => h2 j' (by omega) i hi hxj' hxi⟩

end QECDecodingHardness.AllThree

end S_Path

section S_Lay1

namespace QECDecodingHardness.AllThree

inductive Fam | A | B | C
  deriving DecidableEq

abbrev Slot := ℕ × ℕ × ℕ × ℕ

namespace Lay

def LL (n N : ℕ) : ℕ := 8 * N + 8 * n + 8
def xv (n i : ℕ) : ℕ := 8 * n + 8 + 8 * i
def xe (n e : ℕ) : ℕ := 8 * n - 8 * e

def patch : Fam → Bool | .A => true | .B => false | .C => true

def lam (n N : ℕ) : Fam → ℕ → ℕ
  | .A, i => LL n N - 7 - 4 * i
  | .B, i => LL n N - 5 - 4 * i
  | .C, i => LL n N + 4 + 4 * i

def vlo (n N : ℕ) : Fam → ℕ → ℕ
  | .A, i => LL n N - 7 - 4 * i
  | .B, i => LL n N - 5 - 4 * i
  | .C, _ => LL n N

def vhi (n N : ℕ) : Fam → ℕ → ℕ
  | .A, _ => LL n N - 3
  | .B, _ => LL n N - 1
  | .C, i => LL n N + 4 + 4 * i

def lineLo (n N : ℕ) : Fam → ℕ
  | .A => LL n N - 3 - 4 * N
  | .B => LL n N - 1 - 4 * N
  | .C => LL n N + 4

def lineHi (n N : ℕ) : Fam → ℕ
  | .A => LL n N - 7
  | .B => LL n N - 5
  | .C => LL n N + 4 * N

def elem : Fam → Slot → ℕ
  | .A, p => p.2.1
  | .B, p => p.2.2.1
  | .C, p => p.2.2.2

def OnLine (n N : ℕ) (F : Fam) (e : ℕ) (δ : CNOTDetector) : Prop :=
  δ.1 = patch F ∧ δ.2.1.1 = xe n e ∧ δ.2.1.2 = 4 ∧ lineLo n N F ≤ δ.2.2 ∧ δ.2.2 ≤ lineHi n N F ∧
    δ.2.2 % 2 = lineLo n N F % 2

def OnVert (n N : ℕ) (F : Fam) (i : ℕ) (δ : CNOTDetector) : Prop :=
  δ.1 = patch F ∧ δ.2.1.1 = xv n i ∧ δ.2.1.2 = 8 ∧ vlo n N F i ≤ δ.2.2 ∧ δ.2.2 ≤ vhi n N F i ∧
    δ.2.2 % 2 = vhi n N F i % 2

def OnHor (n N : ℕ) (F : Fam) (p : Slot) (δ : CNOTDetector) : Prop :=
  δ.1 = patch F ∧ δ.2.1.2 = 8 ∧ δ.2.2 = lam n N F p.1 ∧ xe n (elem F p) ≤ δ.2.1.1 ∧
    δ.2.1.1 < xv n p.1 ∧ δ.2.1.1 % 2 = 0

def OnEnd (n N : ℕ) (F : Fam) (p : Slot) (δ : CNOTDetector) : Prop :=
  δ.1 = patch F ∧ δ.2.1.1 = xe n (elem F p) ∧ δ.2.1.2 = 6 ∧ δ.2.2 = lam n N F p.1

def OnWire (n N : ℕ) (F : Fam) (p : Slot) (δ : CNOTDetector) : Prop :=
  OnVert n N F p.1 δ ∨ OnHor n N F p δ ∨ OnEnd n N F p δ

end Lay

end QECDecodingHardness.AllThree

end S_Lay1

section S_Lay2

namespace QECDecodingHardness.AllThree

open Lay

namespace Lay

def lpt (n N : ℕ) (F : Fam) (e j : ℕ) : CNOTDetector :=
  (patch F, (xe n e, 4), lineLo n N F + 2 * j)

def startT (n N : ℕ) : Fam → ℕ
  | .A => LL n N - 3
  | .B => LL n N - 1
  | .C => LL n N

def startPt (n N : ℕ) (F : Fam) (i : ℕ) : CNOTDetector := (patch F, (xv n i, 8), startT n N F)
def endPt (n N : ℕ) (F : Fam) (p : Slot) : CNOTDetector :=
  (patch F, (xe n (elem F p), 6), lam n N F p.1)
def portPt (n N : ℕ) (F : Fam) (p : Slot) : CNOTDetector :=
  (patch F, (xe n (elem F p), 4), lam n N F p.1)

end Lay


set_option maxHeartbeats 4000000 in
theorem G1_wire (n N : ℕ) (hn : 1 ≤ n) (F F' : Fam) (p p' : Slot) (hi : p.1 < N)
    (hi' : p'.1 < N) (he : elem F p < n) (he' : elem F' p' < n) (hne : F' ≠ F ∨ p'.1 ≠ p.1)
    (δ : CNOTDetector) (k : Dir) (hδ : OnWire n N F p δ) (hq : OnWire n N F' p' (nbr δ k)) :
    False := by
  obtain ⟨b, ⟨x, y⟩, t⟩ := δ
  obtain ⟨i, pa, ps, pd⟩ := p
  obtain ⟨i', pa', ps', pd'⟩ := p'
  simp only at hi hi' hne
  cases F <;> cases F' <;> simp only [elem] at he he' <;> cases k <;> cases b <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq] at *) <;>
    omega

set_option maxHeartbeats 4000000 in
theorem G1_line (n N : ℕ) (hn : 1 ≤ n) (F F' : Fam) (p : Slot) (hi : p.1 < N)
    (he : elem F p < n) (e' j' : ℕ) (he' : e' < n) (hj' : j' + 1 < 2 * N)
    (δ : CNOTDetector) (k : Dir) (hδ : OnWire n N F p δ) (hq : nbr δ k = lpt n N F' e' j') :
    δ = endPt n N F p ∧ nbr δ k = portPt n N F p := by
  obtain ⟨b, ⟨x, y⟩, t⟩ := δ
  obtain ⟨i, pa, ps, pd⟩ := p
  simp only at hi
  cases F <;> cases F' <;> simp only [elem] at he ⊢ <;> cases k <;> cases b <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq] at *) <;>
    omega

set_option maxHeartbeats 4000000 in
theorem G2_line (n N : ℕ) (hn : 1 ≤ n) (F F' : Fam) (e j e' j' : ℕ) (he : e < n) (hj : j + 1 < 2 * N)
    (he' : e' < n) (hj' : j' + 1 < 2 * N) (k : Dir)
    (hq : nbr (lpt n N F e j) k = lpt n N F' e' j') :
    F' = F ∧ e' = e ∧ (j' = j + 1 ∨ j' + 1 = j) := by
  cases F <;> cases F' <;> cases k <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq] at *) <;> omega

set_option maxHeartbeats 4000000 in
theorem G2_wire (n N : ℕ) (hn : 1 ≤ n) (F F' : Fam) (e j : ℕ) (p' : Slot) (he : e < n)
    (hj : j + 1 < 2 * N) (hi' : p'.1 < N) (he' : elem F' p' < n) (k : Dir)
    (hq : OnWire n N F' p' (nbr (lpt n N F e j) k)) :
    F' = F ∧ elem F' p' = e ∧ lam n N F' p'.1 = lineLo n N F + 2 * j ∧
      nbr (lpt n N F e j) k = endPt n N F' p' := by
  obtain ⟨i', pa', ps', pd'⟩ := p'
  simp only at hi'
  cases F <;> cases F' <;> simp only [elem] at he' ⊢ <;> cases k <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq] at *) <;> omega

/-- the gate points `tA`, `tB`, `tC` of the layout are exactly wire starts. -/
theorem tri_on_wire (n N : ℕ) (F : Fam) (p : Slot) (hi : p.1 < N) (he : elem F p < n)
    (v : ℕ × ℕ) :
    (OnWire n N F p (tA (LL n N) v) → F = .A ∧ v = (xv n p.1, 8)) ∧
    (OnWire n N F p (tB (LL n N) v) → F = .B ∧ v = (xv n p.1, 8)) ∧
    (OnWire n N F p (tC (LL n N) v) → F = .C ∧ v = (xv n p.1, 8)) := by
  obtain ⟨vx, vy⟩ := v
  obtain ⟨i, pa, ps, pd⟩ := p
  simp only at hi
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  cases F <;> simp only [elem] at he <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq] at *) <;> omega

theorem tri_on_line (n N : ℕ) (F : Fam) (e j : ℕ) (hj : j + 1 < 2 * N) (v : ℕ × ℕ) :
    lpt n N F e j ≠ tA (LL n N) v ∧ lpt n N F e j ≠ tB (LL n N) v ∧
      lpt n N F e j ≠ tC (LL n N) v := by
  obtain ⟨vx, vy⟩ := v
  cases F <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq] at *) <;> omega

end QECDecodingHardness.AllThree

end S_Lay2

section S_Lay3

namespace QECDecodingHardness.AllThree

open Lay

namespace Lay

def wlen (F : Fam) (p : Slot) : ℕ := 6 * p.1 + 4 * elem F p + 8

def vt (n N : ℕ) : Fam → ℕ → ℕ
  | .A, j => LL n N - 3 - 2 * j
  | .B, j => LL n N - 1 - 2 * j
  | .C, j => LL n N + 2 * j

def wpt (n N : ℕ) (F : Fam) (p : Slot) (j : ℕ) : CNOTDetector :=
  if j < 2 * p.1 + 3 then (patch F, (xv n p.1, 8), vt n N F j)
  else if j < 6 * p.1 + 4 * elem F p + 7 then
    (patch F, (xv n p.1 - 2 * (j - (2 * p.1 + 3) + 1), 8), lam n N F p.1)
  else endPt n N F p

end Lay


theorem wpt_cases (n N : ℕ) (F : Fam) (p : Slot) (j : ℕ) :
    (j < 2 * p.1 + 3 ∧ wpt n N F p j = (patch F, (xv n p.1, 8), vt n N F j)) ∨
    (2 * p.1 + 3 ≤ j ∧ j < 6 * p.1 + 4 * elem F p + 7 ∧
      wpt n N F p j = (patch F, (xv n p.1 - 2 * (j - (2 * p.1 + 3) + 1), 8), lam n N F p.1)) ∨
    (6 * p.1 + 4 * elem F p + 7 ≤ j ∧ wpt n N F p j = endPt n N F p) := by
  unfold wpt
  by_cases h1 : j < 2 * p.1 + 3
  · exact Or.inl ⟨h1, if_pos h1⟩
  · rw [if_neg h1]
    by_cases h2 : j < 6 * p.1 + 4 * elem F p + 7
    · exact Or.inr (Or.inl ⟨by omega, h2, if_pos h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, if_neg h2⟩)

set_option maxHeartbeats 4000000 in
theorem wpt_succ (n N : ℕ) (F : Fam) (p : Slot) (hi : p.1 < N) (he : elem F p < n) (j : ℕ)
    (hj : j + 1 < wlen F p) : ∃ k, wpt n N F p (j + 1) = nbr (wpt n N F p j) k := by
  rcases wpt_cases n N F p j with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
  rcases wpt_cases n N F p (j + 1) with ⟨g, e'⟩ | ⟨g, g', e'⟩ | ⟨g, e'⟩ <;>
  rw [e, e'] <;>
  obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi h g e e' ⊢ <;>
  cases F <;> simp only [elem, wlen] at he hj h g ⊢ <;>
    first
    | (exfalso; omega)
    | (refine ⟨.tm, ?_⟩; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega)
    | (refine ⟨.tp, ?_⟩; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega)
    | (refine ⟨.xm, ?_⟩; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega)
    | (refine ⟨.ym, ?_⟩; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega)

set_option maxHeartbeats 4000000 in
theorem wpt_inj (n N : ℕ) (F : Fam) (p : Slot) (hi : p.1 < N) (he : elem F p < n) (j j' : ℕ)
    (hj : j < wlen F p) (hj' : j' < wlen F p) (h : wpt n N F p j = wpt n N F p j') : j = j' := by
  rcases wpt_cases n N F p j with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
  rcases wpt_cases n N F p j' with ⟨f, e'⟩ | ⟨f, f', e'⟩ | ⟨f, e'⟩ <;>
  rw [e, e'] at h <;>
  obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi h ⊢ <;>
  cases F <;> simp only [elem, wlen] at he hj hj' g f ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

set_option maxHeartbeats 4000000 in
theorem wpt_on (n N : ℕ) (F : Fam) (p : Slot) (hi : p.1 < N) (he : elem F p < n) (j : ℕ)
    (hj : j < wlen F p) : OnWire n N F p (wpt n N F p j) := by
  rcases wpt_cases n N F p j with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;> rw [e] <;>
  obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi ⊢ <;>
  cases F <;> simp only [elem, wlen] at he hj g ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

set_option maxHeartbeats 4000000 in
theorem on_wpt (n N : ℕ) (F : Fam) (p : Slot) (hi : p.1 < N) (he : elem F p < n)
    (δ : CNOTDetector) (h : OnWire n N F p δ) : ∃ j < wlen F p, δ = wpt n N F p j := by
  obtain ⟨b, ⟨x, y⟩, t⟩ := δ
  have key : ∀ j, j < wlen F p → (b, (x, y), t) = wpt n N F p j →
      ∃ j < wlen F p, (b, (x, y), t) = wpt n N F p j := fun j h1 h2 => ⟨j, h1, h2⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · cases F
    · apply key ((LL n N - 3 - t) / 2)
      · obtain ⟨i, pa, ps, pd⟩ := p; simp only at hi; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *); omega
      · rcases wpt_cases n N .A p ((LL n N - 3 - t) / 2) with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
          rw [e] <;> obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi g ⊢ <;>
          simp only [elem] at he g ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega
    · apply key ((LL n N - 1 - t) / 2)
      · obtain ⟨i, pa, ps, pd⟩ := p; simp only at hi; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *); omega
      · rcases wpt_cases n N .B p ((LL n N - 1 - t) / 2) with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
          rw [e] <;> obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi g ⊢ <;>
          simp only [elem] at he g ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega
    · apply key ((t - LL n N) / 2)
      · obtain ⟨i, pa, ps, pd⟩ := p; simp only at hi; (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *); omega
      · rcases wpt_cases n N .C p ((t - LL n N) / 2) with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
          rw [e] <;> obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi g ⊢ <;>
          simp only [elem] at he g ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega
  · apply key (2 * p.1 + 3 + (xv n p.1 - x) / 2 - 1)
    · obtain ⟨i, pa, ps, pd⟩ := p; simp only at hi; cases F <;> simp only [elem] at he <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega
    · rcases wpt_cases n N F p (2 * p.1 + 3 + (xv n p.1 - x) / 2 - 1) with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
        rw [e] <;> obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi g ⊢ <;>
        cases F <;> simp only [elem] at he g ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega
  · apply key (wlen F p - 1)
    · simp only [wlen]; omega
    · rcases wpt_cases n N F p (wlen F p - 1) with ⟨g, e⟩ | ⟨g, g', e⟩ | ⟨g, e⟩ <;>
        rw [e] <;> obtain ⟨i, pa, ps, pd⟩ := p <;> simp only at hi g ⊢ <;>
        cases F <;> simp only [elem] at he g ⊢ <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

theorem wpt_zero (n N : ℕ) (F : Fam) (p : Slot) : wpt n N F p 0 = startPt n N F p.1 := by
  unfold wpt; rw [if_pos (by omega)]
  cases F <;> simp [startPt, startT, vt]

theorem wpt_last (n N : ℕ) (F : Fam) (p : Slot) :
    wpt n N F p (wlen F p - 1) = endPt n N F p := by
  unfold wpt wlen; rw [if_neg (by omega), if_neg (by omega)]

end QECDecodingHardness.AllThree

end S_Lay3

section S_Lay4

namespace QECDecodingHardness.AllThree

open Lay Finset

namespace Lay

def InD (n N : ℕ) (P : Finset Slot) (δ : CNOTDetector) : Prop :=
  (∃ F e j, e < n ∧ j + 1 < 2 * N ∧ δ = lpt n N F e j) ∨ (∃ F, ∃ p ∈ P, OnWire n N F p δ)

structure SlotHyp (n N : ℕ) (P : Finset Slot) : Prop where
  hn : 1 ≤ n
  bnd : ∀ p ∈ P, p.1 < N ∧ p.2.1 < n ∧ p.2.2.1 < n ∧ p.2.2.2 < n
  fn : ∀ p ∈ P, ∀ p' ∈ P, p.1 = p'.1 → p = p'

theorem SlotHyp.he {n N : ℕ} {P : Finset Slot} (S : SlotHyp n N P) {p : Slot} (hp : p ∈ P)
    (F : Fam) : elem F p < n := by
  obtain ⟨-, h1, h2, h3⟩ := S.bnd p hp
  cases F <;> assumption

theorem SlotHyp.hi {n N : ℕ} {P : Finset Slot} (S : SlotHyp n N P) {p : Slot} (hp : p ∈ P) :
    p.1 < N := (S.bnd p hp).1

open Classical in
noncomputable def Dset (n N : ℕ) (P : Finset Slot) : Finset CNOTDetector :=
  (cnotDetectors (LL n N)).toFinset.filter (InD n N P)

end Lay

set_option maxHeartbeats 4000000 in
theorem line_facts (n N : ℕ) (F : Fam) (e j : ℕ) (he : e < n) (hj : j + 1 < 2 * N) :
    IsClass (LL n N) (lpt n N F e j) ∧ Interior (lpt n N F e j) ∧
      lpt n N F e j ∈ cnotDetectors (LL n N) := by
  simp only [lpt, mem_cnotDetectors]
  cases F <;> simp only [IsClass, Interior, patch] <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

set_option maxHeartbeats 4000000 in
theorem wire_facts (n N : ℕ) (hn : 1 ≤ n) (F : Fam) (p : Slot) (hi : p.1 < N) (he : elem F p < n)
    (δ : CNOTDetector) (h : OnWire n N F p δ) :
    IsClass (LL n N) δ ∧ Interior δ ∧ δ ∈ cnotDetectors (LL n N) := by
  obtain ⟨b, ⟨x, y⟩, t⟩ := δ
  obtain ⟨i, pa, ps, pd⟩ := p
  simp only at hi
  rw [mem_cnotDetectors]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  cases F <;> simp only [elem] at he <;> simp only [IsClass, Interior] <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

variable {n N : ℕ} {P : Finset Slot}

theorem InD_facts (S : SlotHyp n N P) {δ : CNOTDetector} (h : InD n N P δ) :
    IsClass (LL n N) δ ∧ Interior δ ∧ δ ∈ cnotDetectors (LL n N) := by
  rcases h with ⟨F, e, j, he, hj, rfl⟩ | ⟨F, p, hp, h⟩
  · exact line_facts n N F e j he hj
  · exact wire_facts n N S.hn F p (S.hi hp) (S.he hp F) δ h

theorem mem_Dset (S : SlotHyp n N P) (δ : CNOTDetector) : δ ∈ Dset n N P ↔ InD n N P δ := by
  classical
  unfold Dset
  rw [mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨(InD_facts S h).2.2, h⟩⟩

theorem LL_ge (n N : ℕ) : 3 ≤ LL n N := by simp only [LL]; omega

end QECDecodingHardness.AllThree

end S_Lay4

section S_Lay5

namespace QECDecodingHardness.AllThree

open Lay Finset

namespace Lay
def jport (N : ℕ) : Fam → ℕ → ℕ
  | .A, i => 2 * (N - 1 - i)
  | .B, i => 2 * (N - 1 - i)
  | .C, i => 2 * i
end Lay

theorem port_eq_lpt (n N : ℕ) (F : Fam) (p : Slot) (hi : p.1 < N) :
    portPt n N F p = lpt n N F (elem F p) (jport N F p.1) ∧ jport N F p.1 + 1 < 2 * N := by
  obtain ⟨i, pa, ps, pd⟩ := p
  simp only at hi
  cases F <;> simp only [jport, portPt, lpt, elem, lam, lineLo, LL, Prod.mk.injEq, true_and] <;>
    omega

theorem port_not_wire (n N : ℕ) (F F' : Fam) (p p' : Slot) : ¬ OnWire n N F' p' (portPt n N F p) := by
  simp only [OnWire, OnVert, OnHor, OnEnd, portPt]; omega

theorem start_ne_end (n N : ℕ) (F : Fam) (p : Slot) : startPt n N F p.1 ≠ endPt n N F p := by
  simp [startPt, endPt]

theorem end_on_wire (n N : ℕ) (F : Fam) (p : Slot) : OnWire n N F p (endPt n N F p) :=
  Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

theorem start_eq_tri (n N : ℕ) (i : ℕ) :
    startPt n N .A i = tA (LL n N) (xv n i, 8) ∧ startPt n N .B i = tB (LL n N) (xv n i, 8) ∧
      startPt n N .C i = tC (LL n N) (xv n i, 8) := by
  simp [startPt, startT, tA, tB, tC, patch]

section Fwd

variable {n N : ℕ} {P : Finset Slot} {R : CNOTDetector → CNOTDetector → Prop}
  {T : Set (ℕ × ℕ)}

theorem R_nbr (S : SlotHyp n N P) (PH : PerfectH (LL n N) (Dset n N P) R T) {δ q : CNOTDetector}
    (h : R δ q) : InD n N P δ ∧ InD n N P q ∧ ∃ k, q = nbr δ k := by
  obtain ⟨h1, h2, k, rfl⟩ := PH.link δ q h
  exact ⟨(mem_Dset S _).1 h1, (mem_Dset S _).1 h2, k, rfl⟩

theorem R_ne (S : SlotHyp n N P) (PH : PerfectH (LL n N) (Dset n N P) R T) {δ q : CNOTDetector}
    (h : R δ q) : q ≠ δ := by
  obtain ⟨h1, -, k, rfl⟩ := R_nbr S PH h
  have := InD_facts S h1
  exact nbr_ne δ this.2.1 this.1.2.2.1 k

theorem partner_off_wire (S : SlotHyp n N P) (PH : PerfectH (LL n N) (Dset n N P) R T)
    {F : Fam} {p : Slot} (hp : p ∈ P) {δ q : CNOTDetector} (hδ : OnWire n N F p δ) (h : R δ q)
    (hq : ¬ OnWire n N F p q) : δ = endPt n N F p ∧ q = portPt n N F p := by
  obtain ⟨-, hqD, k, rfl⟩ := R_nbr S PH h
  rcases hqD with ⟨F', e', j', he', hj', hq'⟩ | ⟨F', p', hp', hq'⟩
  · exact G1_line n N S.hn F F' p (S.hi hp) (S.he hp F) e' j' he' hj' δ k hδ hq'
  · by_cases hs : F' = F ∧ p'.1 = p.1
    · obtain ⟨rfl, h1⟩ := hs
      rw [S.fn p' hp' p hp h1] at hq'
      exact absurd hq' hq
    · exfalso
      refine G1_wire n N S.hn F F' p p' (S.hi hp) (S.hi hp') (S.he hp F) (S.he hp' F') ?_ δ k hδ hq'
      by_contra hc; push Not at hc; exact hs ⟨hc.1, hc.2⟩

theorem intri_on_wire (S : SlotHyp n N P) {F : Fam} {p : Slot} (hp : p ∈ P) {δ : CNOTDetector}
    (hδ : OnWire n N F p δ) (ht : InTri (LL n N) T δ) :
    δ = startPt n N F p.1 ∧ (xv n p.1, 8) ∈ T := by
  obtain ⟨v, hv, h⟩ := ht
  have tw := tri_on_wire n N F p (S.hi hp) (S.he hp F) v
  obtain ⟨sA, sB, sC⟩ := start_eq_tri n N p.1
  rcases h with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := tw.1 hδ; exact ⟨sA.symm, hv⟩
  · obtain ⟨rfl, rfl⟩ := tw.2.1 hδ; exact ⟨sB.symm, hv⟩
  · obtain ⟨rfl, rfl⟩ := tw.2.2 hδ; exact ⟨sC.symm, hv⟩

open Classical in
theorem wire_lemma (S : SlotHyp n N P) (PH : PerfectH (LL n N) (Dset n N P) R T)
    (F : Fam) {p : Slot} (hp : p ∈ P) :
    R (endPt n N F p) (portPt n N F p) ↔ (xv n p.1, 8) ∈ T := by
  have hi := S.hi hp
  have he := S.he hp F
  set W := (range (wlen F p)).image (wpt n N F p) with hW
  have memW : ∀ δ, δ ∈ W ↔ OnWire n N F p δ := by
    intro δ
    rw [hW, mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact wpt_on n N F p hi he j (mem_range.1 hj)
    · intro h
      obtain ⟨j, hj, rfl⟩ := on_wpt n N F p hi he δ h
      exact ⟨j, mem_range.2 hj, rfl⟩
  have cardW : W.card = wlen F p := by
    rw [hW, card_image_of_injOn, card_range]
    intro a ha b hb h
    exact wpt_inj n N F p hi he a b (mem_range.1 ha) (mem_range.1 hb) h
  have WD : ∀ δ ∈ W, δ ∈ Dset n N P := fun δ h =>
    (mem_Dset S δ).2 (Or.inr ⟨F, p, hp, (memW δ).1 h⟩)
  set Wi := W.filter (fun δ => ∃ q ∈ W, R δ q)
  set We := W.filter (fun δ => ¬ ∃ q ∈ W, R δ q)
  have hsplit : Wi.card + We.card = W.card := card_filter_add_card_filter_not _
  have evWi : Even Wi.card := by
    let ι : CNOTDetector → CNOTDetector := fun δ => if h : ∃ q, R δ q then Classical.choose h else δ
    have hι : ∀ δ q, R δ q → ι δ = q := by
      intro δ q h
      have h' : ∃ q, R δ q := ⟨q, h⟩
      simp only [ι, dif_pos h']
      exact PH.uniq δ _ _ (Classical.choose_spec h') h
    apply even_card_of_involution ι
    · intro δ hδ
      rw [mem_filter] at hδ ⊢
      obtain ⟨hδW, q, hq, hR⟩ := hδ
      rw [hι δ q hR]
      exact ⟨hq, δ, hδW, PH.symm _ _ hR⟩
    · intro δ hδ
      rw [mem_filter] at hδ
      obtain ⟨-, q, -, hR⟩ := hδ
      rw [hι δ q hR]; exact R_ne S PH hR
    · intro δ hδ
      rw [mem_filter] at hδ
      obtain ⟨-, q, -, hR⟩ := hδ
      rw [hι δ q hR, hι q δ (PH.symm _ _ hR)]
  have evWe : Even We.card := by
    have : Even W.card := by rw [cardW]; exact ⟨3 * p.1 + 2 * elem F p + 4, by simp [wlen]; ring⟩
    rw [← hsplit] at this
    exact (Nat.even_add.1 this).1 evWi
  set st := startPt n N F p.1
  set en := endPt n N F p
  have stW : st ∈ W := by
    rw [memW]; rw [show st = wpt n N F p 0 from (wpt_zero n N F p).symm]
    exact wpt_on n N F p hi he 0 (by simp [wlen])
  have enW : en ∈ W := (memW _).2 (end_on_wire n N F p)
  have hne : st ≠ en := start_ne_end n N F p
  have extW : ∀ δ ∈ We, δ = st ∨ δ = en := by
    intro δ hδ
    rw [mem_filter] at hδ
    obtain ⟨hδW, hext⟩ := hδ
    rcases PH.cover δ (WD δ hδW) with ⟨q, hR⟩ | ht
    · have hq : ¬ OnWire n N F p q := fun h => hext ⟨q, (memW q).2 h, hR⟩
      exact Or.inr (partner_off_wire S PH hp ((memW δ).1 hδW) hR hq).1
    · exact Or.inl (intri_on_wire S hp ((memW δ).1 hδW) ht).1
  have iff_ext : st ∈ We ↔ en ∈ We := by
    have hsub : We ⊆ {st, en} := fun δ hδ => by
      rcases extW δ hδ with rfl | rfl <;> simp
    constructor
    · intro hs
      by_contra he'
      have : We = {st} := by
        ext δ; simp only [mem_singleton]
        constructor
        · intro hδ; rcases extW δ hδ with rfl | rfl; rfl; exact absurd hδ he'
        · rintro rfl; exact hs
      rw [this, card_singleton] at evWe; exact Nat.not_even_one evWe
    · intro hs
      by_contra he'
      have : We = {en} := by
        ext δ; simp only [mem_singleton]
        constructor
        · intro hδ; rcases extW δ hδ with rfl | rfl; exact absurd hδ he'; rfl
        · rintro rfl; exact hs
      rw [this, card_singleton] at evWe; exact Nat.not_even_one evWe
  have en_iff : en ∈ We ↔ R en (portPt n N F p) := by
    rw [mem_filter]
    constructor
    · rintro ⟨-, hext⟩
      rcases PH.cover en (WD en enW) with ⟨q, hR⟩ | ht
      · have hq : ¬ OnWire n N F p q := fun h => hext ⟨q, (memW q).2 h, hR⟩
        have := (partner_off_wire S PH hp (end_on_wire n N F p) hR hq).2
        rw [← this]; exact hR
      · exact absurd (intri_on_wire S hp (end_on_wire n N F p) ht).1.symm hne
    · intro hR
      refine ⟨enW, ?_⟩
      rintro ⟨q, hq, hR'⟩
      rw [PH.uniq _ _ _ hR' hR] at hq
      exact port_not_wire n N F F p p ((memW _).1 hq)
  have st_iff : st ∈ We ↔ (xv n p.1, 8) ∈ T := by
    rw [mem_filter]
    constructor
    · rintro ⟨-, hext⟩
      rcases PH.cover st (WD st stW) with ⟨q, hR⟩ | ht
      · have hq : ¬ OnWire n N F p q := fun h => hext ⟨q, (memW q).2 h, hR⟩
        exact absurd (partner_off_wire S PH hp ((memW st).1 stW) hR hq).1 hne
      · exact (intri_on_wire S hp ((memW st).1 stW) ht).2
    · intro hT
      refine ⟨stW, ?_⟩
      rintro ⟨q, -, hR⟩
      apply PH.excl st q hR
      obtain ⟨sA, sB, sC⟩ := start_eq_tri n N p.1
      refine ⟨_, hT, ?_⟩
      cases F
      · exact Or.inl sA
      · exact Or.inr (Or.inl sB)
      · exact Or.inr (Or.inr sC)
  rw [← en_iff, ← iff_ext, st_iff]

end Fwd

end QECDecodingHardness.AllThree

end S_Lay5

section S_Lay6

namespace QECDecodingHardness.AllThree

open Lay Finset

theorem lpt_inj (n N : ℕ) (F : Fam) (e j j' : ℕ) (h : lpt n N F e j = lpt n N F e j') : j = j' := by
  simp only [lpt, Prod.mk.injEq, true_and] at h; omega

theorem lpt_ne_end (n N : ℕ) (F F' : Fam) (e j : ℕ) (p : Slot) : lpt n N F e j ≠ endPt n N F' p := by
  simp [lpt, endPt]

theorem port_inj (n N : ℕ) (F : Fam) (p p' : Slot) (hi : p.1 < N) (hi' : p'.1 < N)
    (h : portPt n N F p = portPt n N F p') : p.1 = p'.1 := by
  obtain ⟨i, pa, ps, pd⟩ := p
  obtain ⟨i', pa', ps', pd'⟩ := p'
  simp only at hi hi' ⊢
  cases F <;> simp only [portPt, lam, LL, Prod.mk.injEq] at h <;> omega

theorem jport_even (N : ℕ) (F : Fam) (i : ℕ) : jport N F i % 2 = 0 := by
  cases F <;> simp [jport]

section Fwd

variable {n N : ℕ} {P : Finset Slot} {R : CNOTDetector → CNOTDetector → Prop}
  {T : Set (ℕ × ℕ)}

theorem line_lemma (S : SlotHyp n N P) (hN : 1 ≤ N) (PH : PerfectH (LL n N) (Dset n N P) R T)
    (F : Fam) (e : ℕ) (he : e < n) :
    ∃ p ∈ P, elem F p = e ∧ R (portPt n N F p) (endPt n N F p) ∧
      ∀ p' ∈ P, elem F p' = e → R (portPt n N F p') (endPt n N F p') → p' = p := by
  set M := 2 * N - 1 with hM
  let m : ℕ → Prop := fun j => R (lpt n N F e j) (lpt n N F e (j + 1))
  let x : ℕ → Prop := fun j => ∃ p ∈ P, elem F p = e ∧ lpt n N F e j = portPt n N F p ∧
    R (portPt n N F p) (endPt n N F p)
  have hDl : ∀ j, j < M → lpt n N F e j ∈ Dset n N P := fun j hj =>
    (mem_Dset S _).2 (Or.inl ⟨F, e, j, he, by omega, rfl⟩)
  have hx : ∀ j < M, x j → j % 2 = 0 := by
    rintro j - ⟨p, hp, rfl, h1, -⟩
    obtain ⟨h2, -⟩ := port_eq_lpt n N F p (S.hi hp)
    rw [h2] at h1
    rw [lpt_inj n N F _ _ _ h1]; exact jport_even N F p.1
  have hone : ∀ j < M, One3 (j ≠ 0 ∧ m (j - 1)) (j + 1 < M ∧ m j) (x j) := by
    intro j hj
    obtain ⟨q, hq⟩ : ∃ q, R (lpt n N F e j) q := by
      rcases PH.cover (lpt n N F e j) (hDl j hj) with h | ⟨v, -, hv⟩
      · exact h
      · exfalso
        obtain ⟨a1, a2, a3⟩ := tri_on_line n N F e j (by omega) v
        rcases hv with h | h | h
        · exact a1 h
        · exact a2 h
        · exact a3 h
    -- alternatives are characterized by the partner
    have hA : (j ≠ 0 ∧ m (j - 1)) ↔ (j ≠ 0 ∧ q = lpt n N F e (j - 1)) := by
      constructor
      · rintro ⟨h0, hm⟩
        refine ⟨h0, PH.uniq _ _ _ hq ?_⟩
        have := PH.symm _ _ hm
        simpa [show j - 1 + 1 = j by omega] using this
      · rintro ⟨h0, rfl⟩
        refine ⟨h0, ?_⟩
        have := PH.symm _ _ hq
        simpa [m, show j - 1 + 1 = j by omega] using this
    have hB : (j + 1 < M ∧ m j) ↔ (j + 1 < M ∧ q = lpt n N F e (j + 1)) := by
      constructor
      · rintro ⟨h0, hm⟩; exact ⟨h0, PH.uniq _ _ _ hq hm⟩
      · rintro ⟨h0, rfl⟩; exact ⟨h0, hq⟩
    have hC : x j ↔ ∃ p ∈ P, elem F p = e ∧ (lpt n N F e j) = portPt n N F p ∧ q = endPt n N F p := by
      constructor
      · rintro ⟨p, hp, h1, h2, h3⟩
        refine ⟨p, hp, h1, h2, PH.uniq _ _ _ hq ?_⟩
        rw [h2]; exact h3
      · rintro ⟨p, hp, h1, h2, rfl⟩
        exact ⟨p, hp, h1, h2, h2 ▸ hq⟩
    rw [hA, hB, hC]
    -- classify the partner
    obtain ⟨-, hqD, k, rfl⟩ := R_nbr S PH hq
    rcases hqD with ⟨F', e', j', he', hj', hq'⟩ | ⟨F', p', hp', hq'⟩
    · obtain ⟨hF, he2, hjj⟩ := G2_line n N S.hn F F' e j e' j' he (by omega) he' hj' k hq'
      subst F' e'
      rw [hq']
      have nC : ¬ ∃ p ∈ P, elem F p = e ∧ (lpt n N F e j) = portPt n N F p ∧ lpt n N F e j' = endPt n N F p :=
        fun ⟨p, _, _, _, h⟩ => lpt_ne_end n N F F e j' p h
      rcases hjj with rfl | rfl
      · right; left
        refine ⟨fun ⟨_, h⟩ => ?_, ⟨by omega, rfl⟩, nC⟩
        have := lpt_inj n N F e _ _ h; omega
      · left
        refine ⟨⟨by omega, by simp⟩, fun ⟨_, h⟩ => ?_, nC⟩
        have := lpt_inj n N F e _ _ h; omega
    · obtain ⟨hF, hel, hlam, hend⟩ :=
        G2_wire n N S.hn F F' e j p' he (by omega) (S.hi hp') (S.he hp' F') k hq'
      subst F'
      rw [hend]
      right; right
      refine ⟨fun ⟨_, h⟩ => lpt_ne_end n N F F e _ p' h.symm,
        fun ⟨_, h⟩ => lpt_ne_end n N F F e _ p' h.symm, p', hp', hel, ?_, rfl⟩
      simp only [lpt, portPt, hel, hlam]
  obtain ⟨j, hj, hxj, huniq⟩ := path_parity_odd M (by omega) m x hone hx
  obtain ⟨p, hp, h1, h2, h3⟩ := hxj
  refine ⟨p, hp, h1, h3, fun p' hp' h1' h3' => ?_⟩
  obtain ⟨h4, h5⟩ := port_eq_lpt n N F p' (S.hi hp')
  have hx' : x (jport N F p'.1) := ⟨p', hp', h1', by rw [h4, h1'], h3'⟩
  have hjj := huniq _ (by omega) hx'
  have : portPt n N F p' = portPt n N F p := by
    rw [h4, h1', hjj, h2]
  exact S.fn p' hp' p hp (port_inj n N F p' p (S.hi hp') (S.hi hp) this)

end Fwd

end QECDecodingHardness.AllThree

namespace QECDecodingHardness.AllThree

open Lay Finset

/-- Forward direction of the layout: a perfect hypergraph matching yields an exact cover. -/
theorem fwd_cover {n N : ℕ} {P : Finset Slot} {R : CNOTDetector → CNOTDetector → Prop}
    {T : Set (ℕ × ℕ)} (S : SlotHyp n N P) (hN : 1 ≤ N) (PH : PerfectH (LL n N) (Dset n N P) R T)
    (F : Fam) (e : ℕ) (he : e < n) :
    ∃ p ∈ P, elem F p = e ∧ (xv n p.1, 8) ∈ T ∧
      ∀ p' ∈ P, elem F p' = e → (xv n p'.1, 8) ∈ T → p' = p := by
  obtain ⟨p, hp, h1, h2, h3⟩ := line_lemma S hN PH F e he
  have key : ∀ p ∈ P, R (portPt n N F p) (endPt n N F p) ↔ (xv n p.1, 8) ∈ T := fun p hp =>
    ⟨fun h => (wire_lemma S PH F hp).1 (PH.symm _ _ h),
     fun h => PH.symm _ _ ((wire_lemma S PH F hp).2 h)⟩
  exact ⟨p, hp, h1, (key p hp).1 h2, fun p' hp' h1' h2' => h3 p' hp' h1' ((key p' hp').2 h2')⟩

end QECDecodingHardness.AllThree

end S_Lay6

section S_Lay7

namespace QECDecodingHardness.AllThree

open Lay Finset

set_option maxHeartbeats 4000000 in
theorem wire_disj (n N : ℕ) (F F' : Fam) (p p' : Slot) (hi : p.1 < N) (hi' : p'.1 < N)
    (he : elem F p < n) (he' : elem F' p' < n) (δ : CNOTDetector)
    (h : OnWire n N F p δ) (h' : OnWire n N F' p' δ) : F = F' ∧ p.1 = p'.1 := by
  obtain ⟨b, ⟨x, y⟩, t⟩ := δ
  obtain ⟨i, pa, ps, pd⟩ := p
  obtain ⟨i', pa', ps', pd'⟩ := p'
  simp only at hi hi' ⊢
  cases F <;> cases F' <;> simp only [elem] at he he' <;> cases b <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

set_option maxHeartbeats 4000000 in
theorem line_disj (n N : ℕ) (F F' : Fam) (e e' j j' : ℕ) (he : e < n) (he' : e' < n)
    (hj : j + 1 < 2 * N) (hj' : j' + 1 < 2 * N) (h : lpt n N F e j = lpt n N F' e' j') :
    F = F' ∧ e = e' ∧ j = j' := by
  cases F <;> cases F' <;> (simp only [OnWire, OnVert, OnHor, OnEnd, OnLine, lpt, startPt, startT, endPt, portPt, nbr, patch, lam, vlo, vhi, lineLo, lineHi, xv, xe, LL, elem, tA, tB, tC, vt, wlen, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, true_or, or_true, Bool.true_eq_false, Bool.false_eq_true, true_and, and_true, false_and, and_false, false_or, or_false, Prod.mk.injEq, true_implies, false_implies, implies_true] at *) <;> omega

theorem wpt_ne_lpt (n N : ℕ) (F F' : Fam) (p : Slot) (e j j' : ℕ) :
    wpt n N F p j ≠ lpt n N F' e j' := by
  rcases wpt_cases n N F p j with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
    simp [lpt, endPt]

variable {n N : ℕ} {P : Finset Slot}

theorem wpt_eq (S : SlotHyp n N P) {F F' : Fam} {p p' : Slot} (hp : p ∈ P) (hp' : p' ∈ P)
    {j j' : ℕ} (hj : j < wlen F p) (hj' : j' < wlen F' p')
    (h : wpt n N F p j = wpt n N F' p' j') : F = F' ∧ p = p' ∧ j = j' := by
  obtain ⟨rfl, h1⟩ := wire_disj n N F F' p p' (S.hi hp) (S.hi hp') (S.he hp F) (S.he hp' F') _
    (wpt_on n N F p (S.hi hp) (S.he hp F) j hj) (h ▸ wpt_on n N F' p' (S.hi hp') (S.he hp' F') j' hj')
  obtain rfl := S.fn p hp p' hp' h1
  exact ⟨rfl, rfl, wpt_inj n N F p (S.hi hp) (S.he hp F) j j' hj hj' h⟩

end QECDecodingHardness.AllThree

end S_Lay7

section S_Lay8

namespace QECDecodingHardness.AllThree

open Lay Finset

namespace Lay

def LOK (c j : ℕ) : Prop := (j < c ∧ j % 2 = 0) ∨ (c < j ∧ j % 2 = 1)

def Rb (n N : ℕ) (P U : Finset Slot) (d q : CNOTDetector) : Prop :=
  (∃ F, ∃ p ∈ P, ∃ j j', j < wlen F p ∧ j' < wlen F p ∧ d = wpt n N F p j ∧
      q = wpt n N F p j' ∧
      ((j' = j + 1 ∧ (j % 2 = 1 ↔ p ∈ U)) ∨ (j = j' + 1 ∧ (j' % 2 = 1 ↔ p ∈ U)))) ∨
  (∃ F e j j', e < n ∧ j + 1 < 2 * N ∧ j' + 1 < 2 * N ∧ d = lpt n N F e j ∧ q = lpt n N F e j' ∧
      ∃ p ∈ U, elem F p = e ∧
        ((j' = j + 1 ∧ LOK (jport N F p.1) j) ∨ (j = j' + 1 ∧ LOK (jport N F p.1) j'))) ∨
  (∃ F, ∃ p ∈ U,
      (d = wpt n N F p (wlen F p - 1) ∧ q = lpt n N F (elem F p) (jport N F p.1)) ∨
      (q = wpt n N F p (wlen F p - 1) ∧ d = lpt n N F (elem F p) (jport N F p.1)))

def Tb (n : ℕ) (U : Finset Slot) : Set (ℕ × ℕ) := {v | ∃ p ∈ U, v = (xv n p.1, 8)}

structure ExactCover (n : ℕ) (P U : Finset Slot) : Prop where
  sub : U ⊆ P
  cov : ∀ F, ∀ e < n, ∃ p ∈ U, elem F p = e
  uniq : ∀ F, ∀ p ∈ U, ∀ p' ∈ U, elem F p = elem F p' → p = p'

end Lay

theorem wlen_ge (F : Fam) (p : Slot) : 8 ≤ wlen F p ∧ wlen F p % 2 = 0 := by
  simp only [wlen]; omega

theorem lpt_succ (n N : ℕ) (F : Fam) (e j : ℕ) : lpt n N F e (j + 1) = nbr (lpt n N F e j) .tp := by
  simp only [lpt, nbr]; ring_nf

theorem lpt_pred (n N : ℕ) (F : Fam) (e j : ℕ) : lpt n N F e j = nbr (lpt n N F e (j + 1)) .tm := by
  simp only [lpt, nbr, Prod.mk.injEq, true_and]; omega

theorem port_end (n N : ℕ) (F : Fam) (p : Slot) :
    portPt n N F p = nbr (endPt n N F p) .ym ∧ endPt n N F p = nbr (portPt n N F p) .yp := by
  simp [portPt, endPt, nbr]

theorem start_wpt (n N : ℕ) (p : Slot) :
    tA (LL n N) (xv n p.1, 8) = wpt n N .A p 0 ∧ tB (LL n N) (xv n p.1, 8) = wpt n N .B p 0 ∧
      tC (LL n N) (xv n p.1, 8) = wpt n N .C p 0 := by
  rw [wpt_zero, wpt_zero, wpt_zero]
  obtain ⟨a, b, c⟩ := start_eq_tri n N p.1
  exact ⟨a.symm, b.symm, c.symm⟩

section Bwd

variable {n N : ℕ} {P U : Finset Slot}

theorem bwd_perfect (S : SlotHyp n N P) (hN : 1 ≤ N) (EC : ExactCover n P U) :
    PerfectH (LL n N) (Dset n N P) (Rb n N P U) (Tb n U) := by
  have hwD : ∀ F, ∀ p ∈ P, ∀ j, j < wlen F p → wpt n N F p j ∈ Dset n N P := fun F p hp j hj =>
    (mem_Dset S _).2 (Or.inr ⟨F, p, hp, wpt_on n N F p (S.hi hp) (S.he hp F) j hj⟩)
  have hlD : ∀ F e j, e < n → j + 1 < 2 * N → lpt n N F e j ∈ Dset n N P := fun F e j he hj =>
    (mem_Dset S _).2 (Or.inl ⟨F, e, j, he, hj, rfl⟩)
  have hjp : ∀ F, ∀ p ∈ P, jport N F p.1 + 1 < 2 * N ∧ jport N F p.1 % 2 = 0 := fun F p hp =>
    ⟨(port_eq_lpt n N F p (S.hi hp)).2, jport_even N F p.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- symm
    rintro d q (⟨F, p, hp, j, j', hj, hj', rfl, rfl, h⟩ |
      ⟨F, e, j, j', he, hj, hj', rfl, rfl, p, hpU, hpe, h⟩ | ⟨F, p, hpU, h⟩)
    · exact Or.inl ⟨F, p, hp, j', j, hj', hj, rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inl ⟨F, e, j', j, he, hj', hj, rfl, rfl, p, hpU, hpe, h.symm⟩)
    · exact Or.inr (Or.inr ⟨F, p, hpU, h.symm⟩)
  · -- link
    rintro d q (⟨F, p, hp, j, j', hj, hj', rfl, rfl, h⟩ |
      ⟨F, e, j, j', he, hj, hj', rfl, rfl, p, hpU, hpe, h⟩ | ⟨F, p, hpU, h⟩)
    · refine ⟨hwD F p hp j hj, hwD F p hp j' hj', ?_⟩
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact wpt_succ n N F p (S.hi hp) (S.he hp F) j hj'
      · obtain ⟨k, hk⟩ := wpt_succ n N F p (S.hi hp) (S.he hp F) j' hj
        have hf := wire_facts n N S.hn F p (S.hi hp) (S.he hp F) _
          (wpt_on n N F p (S.hi hp) (S.he hp F) j' hj')
        refine ⟨k.opp, ?_⟩
        rw [hk, nbr_nbr_opp _ hf.2.1 hf.1.2.2.1]
    · refine ⟨hlD F e j he hj, hlD F e j' he hj', ?_⟩
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨.tp, lpt_succ n N F e j⟩
      · exact ⟨.tm, lpt_pred n N F e j'⟩
    · have hp := EC.sub hpU
      have hl := wlen_ge F p
      obtain ⟨h1, h2⟩ := port_eq_lpt n N F p (S.hi hp)
      have hw := wpt_last n N F p
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hwD F p hp _ (by omega), hlD F _ _ (S.he hp F) h2, .ym, ?_⟩
        rw [hw, ← h1]; exact (port_end n N F p).1
      · refine ⟨hlD F _ _ (S.he hp F) h2, hwD F p hp _ (by omega), .yp, ?_⟩
        rw [hw, ← h1]; exact (port_end n N F p).2
  · -- tri
    rintro v ⟨p, hpU, rfl⟩
    have hp := EC.sub hpU
    have hl := wlen_ge
    obtain ⟨a, b, c⟩ := start_wpt n N p
    rw [a, b, c]
    exact ⟨hwD _ p hp 0 (by have := hl .A p; omega), hwD _ p hp 0 (by have := hl .B p; omega),
      hwD _ p hp 0 (by have := hl .C p; omega)⟩
  · -- uniq
    intro d q q' h h'
    rcases h with ⟨F, p, hp, j, j', hj, hj', rfl, rfl, hc⟩ |
      ⟨F, e, j, j', he, hj, hj', rfl, rfl, p, hpU, hpe, hc⟩ | ⟨F, p, hpU, hc⟩ <;>
    rcases h' with ⟨F2, p2, hp2, j2, j2', hj2, hj2', hd, rfl, hc2⟩ |
      ⟨F2, e2, j2, j2', he2, hj2, hj2', hd, rfl, p2, hpU2, hpe2, hc2⟩ | ⟨F2, p2, hpU2, hc2⟩
    -- W / W
    · obtain ⟨rfl, rfl, rfl⟩ := wpt_eq S hp hp2 hj hj2 hd
      congr 1
      by_cases hu : p ∈ U <;> simp only [hu, iff_true, iff_false] at hc hc2 <;> omega
    · exact absurd hd (wpt_ne_lpt n N F F2 p e2 j j2)
    · rcases hc2 with ⟨hd, rfl⟩ | ⟨rfl, hd⟩
      · obtain ⟨rfl, rfl, rfl⟩ := wpt_eq S hp (EC.sub hpU2) hj (by have := wlen_ge F2 p2; omega) hd
        have := wlen_ge F p
        simp only [hpU2, iff_true] at hc; omega
      · exact absurd hd (wpt_ne_lpt n N F F2 p _ j _)
    -- L / W
    · exact absurd hd.symm (wpt_ne_lpt n N F2 F p2 e j2 j)
    -- L / L
    · obtain ⟨rfl, rfl, rfl⟩ := line_disj n N F F2 e e2 j j2 he he2 hj hj2 hd
      obtain rfl := EC.uniq F p hpU p2 hpU2 (hpe.trans hpe2.symm)
      congr 1
      simp only [LOK] at hc hc2; omega
    · rcases hc2 with ⟨hd, rfl⟩ | ⟨rfl, hd⟩
      · exact absurd hd.symm (wpt_ne_lpt n N F2 F p2 e _ j)
      · obtain ⟨rfl, h1, h2⟩ := line_disj n N F F2 e _ j _ he (S.he (EC.sub hpU2) F2) hj
          (hjp F2 p2 (EC.sub hpU2)).1 hd
        obtain rfl := EC.uniq F p hpU p2 hpU2 (hpe.trans h1)
        have := (hjp F p (EC.sub hpU)).2
        simp only [LOK] at hc; omega
    -- P / W
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := wpt_eq S (EC.sub hpU) hp2 (by have := wlen_ge F p; omega) hj2 hd
        have := wlen_ge F p
        simp only [hpU, iff_true] at hc2; omega
      · exact absurd hd.symm (wpt_ne_lpt n N F2 F p2 _ j2 _)
    -- P / L
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hd (wpt_ne_lpt n N F F2 p e2 _ j2)
      · obtain ⟨rfl, h1, h2⟩ := line_disj n N F F2 _ e2 _ j2 (S.he (EC.sub hpU) F) he2
          (hjp F p (EC.sub hpU)).1 hj2 hd
        obtain rfl := EC.uniq F p2 hpU2 p hpU (hpe2.trans h1.symm)
        have := (hjp F p2 (EC.sub hpU2)).2
        simp only [LOK] at hc2; omega
    -- P / P
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨hd, rfl⟩ | ⟨rfl, hd⟩
      · obtain ⟨rfl, rfl, -⟩ := wpt_eq S (EC.sub hpU) (EC.sub hpU2)
          (by have := wlen_ge F p; omega) (by have := wlen_ge F2 p2; omega) hd
        rfl
      · exact absurd hd (wpt_ne_lpt n N F F2 p _ _ _)
      · exact absurd hd.symm (wpt_ne_lpt n N F2 F p2 _ _ _)
      · obtain ⟨rfl, h1, h2⟩ := line_disj n N F F2 _ _ _ _ (S.he (EC.sub hpU) F)
          (S.he (EC.sub hpU2) F2) (hjp F p (EC.sub hpU)).1 (hjp F2 p2 (EC.sub hpU2)).1 hd
        obtain rfl := EC.uniq F p hpU p2 hpU2 h1
        rfl
  · -- cover
    intro d hd
    rw [mem_Dset S] at hd
    rcases hd with ⟨F, e, j, he, hj, rfl⟩ | ⟨F, p, hp, hw⟩
    · left
      obtain ⟨p, hpU, hpe⟩ := EC.cov F e he
      obtain ⟨hc1, hc2⟩ := hjp F p (EC.sub hpU)
      rcases lt_trichotomy j (jport N F p.1) with hlt | heq | hgt
      · by_cases h2 : j % 2 = 0
        · exact ⟨_, Or.inr (Or.inl ⟨F, e, j, j + 1, he, hj, by omega, rfl, rfl, p, hpU, hpe,
            Or.inl ⟨rfl, Or.inl ⟨hlt, h2⟩⟩⟩)⟩
        · exact ⟨_, Or.inr (Or.inl ⟨F, e, j, j - 1, he, hj, by omega, rfl, rfl, p, hpU, hpe,
            Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩)⟩
      · refine ⟨wpt n N F p (wlen F p - 1), Or.inr (Or.inr ⟨F, p, hpU, Or.inr ⟨rfl, ?_⟩⟩)⟩
        rw [hpe, heq]
      · by_cases h2 : j % 2 = 1
        · exact ⟨_, Or.inr (Or.inl ⟨F, e, j, j + 1, he, hj, by omega, rfl, rfl, p, hpU, hpe,
            Or.inl ⟨rfl, Or.inr ⟨hgt, h2⟩⟩⟩)⟩
        · exact ⟨_, Or.inr (Or.inl ⟨F, e, j, j - 1, he, hj, by omega, rfl, rfl, p, hpU, hpe,
            Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩)⟩
    · obtain ⟨j, hj, rfl⟩ := on_wpt n N F p (S.hi hp) (S.he hp F) d hw
      have hl := wlen_ge F p
      by_cases hu : p ∈ U
      · by_cases h0 : j = 0
        · subst h0
          right
          refine ⟨(xv n p.1, 8), ⟨p, hu, rfl⟩, ?_⟩
          obtain ⟨a, b, c⟩ := start_wpt n N p
          cases F
          · exact Or.inl a.symm
          · exact Or.inr (Or.inl b.symm)
          · exact Or.inr (Or.inr c.symm)
        left
        by_cases hlast : j = wlen F p - 1
        · subst hlast
          exact ⟨_, Or.inr (Or.inr ⟨F, p, hu, Or.inl ⟨rfl, rfl⟩⟩)⟩
        by_cases h2 : j % 2 = 1
        · exact ⟨_, Or.inl ⟨F, p, hp, j, j + 1, hj, by omega, rfl, rfl,
            Or.inl ⟨rfl, iff_of_true h2 hu⟩⟩⟩
        · exact ⟨_, Or.inl ⟨F, p, hp, j, j - 1, hj, by omega, rfl, rfl,
            Or.inr ⟨by omega, iff_of_true (by omega) hu⟩⟩⟩
      · left
        by_cases h2 : j % 2 = 0
        · exact ⟨_, Or.inl ⟨F, p, hp, j, j + 1, hj, by omega, rfl, rfl,
            Or.inl ⟨rfl, iff_of_false (by omega) hu⟩⟩⟩
        · exact ⟨_, Or.inl ⟨F, p, hp, j, j - 1, hj, by omega, rfl, rfl,
            Or.inr ⟨by omega, iff_of_false (by omega) hu⟩⟩⟩
  · -- excl
    rintro d q h ⟨v, ⟨p, hpU, rfl⟩, hv⟩
    have hp := EC.sub hpU
    obtain ⟨X, rfl⟩ : ∃ X, d = wpt n N X p 0 := by
      obtain ⟨a, b, c⟩ := start_wpt n N p
      rcases hv with rfl | rfl | rfl
      · exact ⟨_, a⟩
      · exact ⟨_, b⟩
      · exact ⟨_, c⟩
    have hl := wlen_ge X p
    rcases h with ⟨F, p2, hp2, j, j', hj, hj', hd, rfl, hc⟩ |
      ⟨F, e, j, j', he, hj, hj', hd, rfl, -⟩ | ⟨F, p2, hpU2, hc⟩
    · obtain ⟨rfl, rfl, rfl⟩ := wpt_eq S hp hp2 (by omega) hj hd
      simp only [hpU, iff_true] at hc; omega
    · exact wpt_ne_lpt n N X F p e 0 j hd
    · rcases hc with ⟨hd, -⟩ | ⟨-, hd⟩
      · have hl2 := wlen_ge F p2
        obtain ⟨rfl, rfl, h⟩ := wpt_eq S hp (EC.sub hpU2) (by omega) (by omega) hd
        omega
      · exact wpt_ne_lpt n N X F p _ 0 _ hd

end Bwd

end QECDecodingHardness.AllThree

end S_Lay8

section S_Lay9

namespace QECDecodingHardness.AllThree

open Lay Finset

variable {n N : ℕ} {P : Finset Slot}

theorem layout_iff (S : SlotHyp n N P) (hN : 1 ≤ N) :
    (∃ (R : CNOTDetector → CNOTDetector → Prop) (T : Set (ℕ × ℕ)),
      PerfectH (LL n N) (Dset n N P) R T) ↔ ∃ U, ExactCover n P U := by
  classical
  constructor
  · rintro ⟨R, T, PH⟩
    refine ⟨P.filter (fun p => (xv n p.1, 8) ∈ T), filter_subset _ _, ?_, ?_⟩
    · intro F e he
      obtain ⟨p, hp, h1, h2, -⟩ := fwd_cover S hN PH F e he
      exact ⟨p, mem_filter.2 ⟨hp, h2⟩, h1⟩
    · intro F p hp p' hp' h
      rw [mem_filter] at hp hp'
      obtain ⟨q, -, -, -, hq⟩ := fwd_cover S hN PH F (elem F p) (S.he hp.1 F)
      rw [hq p hp.1 rfl hp.2, hq p' hp'.1 h.symm hp'.2]
  · rintro ⟨U, EC⟩
    exact ⟨_, _, bwd_perfect S hN EC⟩

theorem tcnot_layout_core (S : SlotHyp n N P) (hN : 1 ≤ N) :
    (∃ e : Error (transversalCNOTZ (LL n N)), Allowed _ e ∧
        syndrome _ e = cnotSyn (LL n N) (Dset n N P) ∧ errorWeight e ≤ (Dset n N P).card) ↔
      ∃ U, ExactCover n P U := by
  rw [tcnot_bridge (LL n N) (LL_ge n N) (Dset n N P)
    (fun d hd => InD_facts S ((mem_Dset S d).1 hd)), layout_iff S hN]

end QECDecodingHardness.AllThree

end S_Lay9

section S_Inst

namespace QECDecodingHardness.AllThree

open Lay Finset PricingWithTips

def slotIdx (n a s d : ℕ) : ℕ := a * n ^ 2 + s * n + d

theorem slotIdx_digits (n a s d : ℕ) (hs : s < n) (hd : d < n) :
    slotIdx n a s d % n = d ∧ slotIdx n a s d / n % n = s ∧ slotIdx n a s d / n / n = a := by
  have hn : 0 < n := by omega
  have e1 : slotIdx n a s d = d + n * (s + n * a) := by simp only [slotIdx]; ring
  have h1 : slotIdx n a s d % n = d := by
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have h2 : slotIdx n a s d / n = s + n * a := by
    rw [e1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hd, zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [h2, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hs, zero_add]

theorem slotIdx_lt (n a s d : ℕ) (ha : a < n) (hs : s < n) (hd : d < n) :
    slotIdx n a s d < n ^ 3 := by
  have e1 : slotIdx n a s d = (a * n + s) * n + d := by simp only [slotIdx]; ring
  have h1 : a * n + s + 1 ≤ n * n := by nlinarith
  have h2 : (a * n + s) * n + d + 1 ≤ n * n * n := by nlinarith
  rw [e1]; nlinarith

def slotsOf (I : ThreeDMInstance) : Finset Slot :=
  (univ.filter (fun t : Fin I.1 × Fin I.1 × Fin I.1 => I.2 t.1 t.2.1 t.2.2 = true)).image
    (fun t => (slotIdx I.1 t.1 t.2.1 t.2.2, t.1.val, t.2.1.val, t.2.2.val))

theorem mem_slotsOf (I : ThreeDMInstance) (p : Slot) :
    p ∈ slotsOf I ↔ ∃ (a s d : Fin I.1), I.2 a s d = true ∧
      p = (slotIdx I.1 a s d, a.val, s.val, d.val) := by
  simp only [slotsOf, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, s, d, h, rfl⟩; exact ⟨a, s, d, h, rfl⟩
  · rintro ⟨a, s, d, h, rfl⟩; exact ⟨a, s, d, h, rfl⟩

theorem slotHyp_of (I : ThreeDMInstance) (hn : 1 ≤ I.1) : SlotHyp I.1 (I.1 ^ 3) (slotsOf I) := by
  refine ⟨hn, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, s, d, -, rfl⟩ := (mem_slotsOf I p).1 hp
    exact ⟨slotIdx_lt _ _ _ _ a.2 s.2 d.2, a.2, s.2, d.2⟩
  · intro p hp p' hp' h
    obtain ⟨a, s, d, -, rfl⟩ := (mem_slotsOf I p).1 hp
    obtain ⟨a', s', d', -, rfl⟩ := (mem_slotsOf I p').1 hp'
    simp only at h
    obtain ⟨h1, h2, h3⟩ := slotIdx_digits I.1 a s d s.2 d.2
    obtain ⟨h1', h2', h3'⟩ := slotIdx_digits I.1 a' s' d' s'.2 d'.2
    rw [h] at h1 h2 h3
    have ea : (a : ℕ) = a' := h3.symm.trans h3'
    have es : (s : ℕ) = s' := h2.symm.trans h2'
    have ed : (d : ℕ) = d' := h1.symm.trans h1'
    rw [ea, es, ed]

theorem ec_iff_3dm (I : ThreeDMInstance) :
    (∃ U, ExactCover I.1 (slotsOf I) U) ↔ ThreeDMYes I := by
  classical
  obtain ⟨n, E⟩ := I
  simp only [ThreeDMYes, HasPerfect3DMatching]
  constructor
  · rintro ⟨U, EC⟩
    -- the unique slot of each buyer
    have hA : ∀ b : Fin n, ∃ p ∈ U, elem .A p = b := fun b => EC.cov .A b b.2
    choose pA hpA hpAe using hA
    have hbnd : ∀ b, (pA b).2.2.1 < n ∧ (pA b).2.2.2 < n := by
      intro b
      obtain ⟨a, s, d, -, h⟩ := (mem_slotsOf ⟨n, E⟩ _).1 (EC.sub (hpA b))
      rw [h]; exact ⟨s.2, d.2⟩
    refine ⟨⟨fun b => some (⟨(pA b).2.2.1, (hbnd b).1⟩, ⟨(pA b).2.2.2, (hbnd b).2⟩), ?_, ?_⟩, ?_, ?_⟩
    · intro b₁ b₂ s d₁ d₂ h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      have : pA b₁ = pA b₂ := EC.uniq .B _ (hpA b₁) _ (hpA b₂)
        (by simp only [elem]; have := congrArg Fin.val h₁.1; have := congrArg Fin.val h₂.1; simp_all)
      ext; rw [← hpAe b₁, ← hpAe b₂, this]
    · intro b₁ b₂ s₁ s₂ d h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      have : pA b₁ = pA b₂ := EC.uniq .C _ (hpA b₁) _ (hpA b₂)
        (by simp only [elem]; have := congrArg Fin.val h₁.2; have := congrArg Fin.val h₂.2; simp_all)
      ext; rw [← hpAe b₁, ← hpAe b₂, this]
    · intro b; exact ⟨_, _, rfl⟩
    · intro b s d h
      simp only [Allocation.Trades, Option.some.injEq, Prod.mk.injEq] at h
      have hs := congrArg Fin.val h.1
      have hd := congrArg Fin.val h.2
      simp only at hs hd
      obtain ⟨a', s', d', he, hp⟩ := (mem_slotsOf ⟨n, E⟩ _).1 (EC.sub (hpA b))
      have hb := hpAe b
      have c1 := congrArg (fun p : Slot => p.2.1) hp
      have c2 := congrArg (fun p : Slot => p.2.2.1) hp
      have c3 := congrArg (fun p : Slot => p.2.2.2) hp
      simp only [elem] at hb c1 c2 c3
      have e1 : a' = b := Fin.ext (by omega)
      have e2 : s' = s := Fin.ext (by omega)
      have e3 : d' = d := Fin.ext (by omega)
      subst e1 e2 e3; exact he
  · rintro ⟨A, hperf, hedge⟩
    choose sOf dOf hsd using hperf
    let U : Finset Slot := univ.image (fun b : Fin n =>
      (slotIdx n b (sOf b) (dOf b), b.val, (sOf b).val, (dOf b).val))
    have hsinj : Function.Injective sOf := by
      intro b₁ b₂ h
      exact A.store_unique (hsd b₁) (h ▸ hsd b₂)
    have hdinj : Function.Injective dOf := by
      intro b₁ b₂ h
      exact A.courier_unique (hsd b₁) (h ▸ hsd b₂)
    have hssurj := (Finite.injective_iff_surjective.1 hsinj)
    have hdsurj := (Finite.injective_iff_surjective.1 hdinj)
    refine ⟨U, ⟨?_, ?_, ?_⟩⟩
    · intro p hp
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      exact (mem_slotsOf ⟨n, E⟩ _).2 ⟨b, sOf b, dOf b, hedge _ _ _ (hsd b), rfl⟩
    · intro F e he
      cases F
      · exact ⟨_, mem_image.2 ⟨⟨e, he⟩, mem_univ _, rfl⟩, rfl⟩
      · obtain ⟨b, hb⟩ := hssurj ⟨e, he⟩
        exact ⟨_, mem_image.2 ⟨b, mem_univ _, rfl⟩, by simp [elem, hb]⟩
      · obtain ⟨b, hb⟩ := hdsurj ⟨e, he⟩
        exact ⟨_, mem_image.2 ⟨b, mem_univ _, rfl⟩, by simp [elem, hb]⟩
    · intro F p hp p' hp' h
      obtain ⟨b, -, rfl⟩ := mem_image.1 hp
      obtain ⟨b', -, rfl⟩ := mem_image.1 hp'
      have : b = b' := by
        cases F
        · exact Fin.ext h
        · exact hsinj (Fin.ext h)
        · exact hdinj (Fin.ext h)
      rw [this]

end QECDecodingHardness.AllThree

end S_Inst

section S_PolyBase

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree

section PolyHelpers

variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

@[fun_prop] theorem poly_decide_and {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have := Poly.comp Poly.bool_and (Poly.pair hp hq)
  simpa only [Bool.decide_and] using this

@[fun_prop] theorem poly_decide_or {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∨ q x)) := by
  have := Poly.comp Poly.bool_or (Poly.pair hp hq)
  simpa only [Bool.decide_or] using this

@[fun_prop] theorem poly_decide_not {p : α → Prop} [DecidablePred p]
    (hp : Poly (fun x => decide (p x))) : Poly (fun x => decide (¬ p x)) := by
  have := Poly.comp Poly.bool_not hp
  simpa only [decide_not] using this

@[fun_prop] theorem poly_bool_eq {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := by
  have h : (fun x => decide (f x = g x)) = fun x => (f x && g x) || (!f x && !g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [h]; fun_prop

@[fun_prop] theorem poly_prod_eq [DecidableEq β] [DecidableEq γ] {f g : α → β × γ}
    (h1 : Poly (fun x => decide ((f x).1 = (g x).1)))
    (h2 : Poly (fun x => decide ((f x).2 = (g x).2))) :
    Poly (fun x => decide (f x = g x)) := by
  have := Poly.comp Poly.bool_and (Poly.pair h1 h2)
  simpa only [Prod.ext_iff, Bool.decide_and] using this

@[fun_prop] theorem poly_list_drop [Inhabited β] : Poly (fun x : List β × ℕ => x.1.drop x.2) :=
  ⟨OAI.MetricKMedian.Binary.PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_list_drop_comp [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).drop (g x)) :=
  Poly.comp poly_list_drop (Poly.pair hf hg)

@[fun_prop] theorem poly_length_comp [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).length) := Poly.comp Poly.list_length hf

@[fun_prop] theorem poly_isEmpty_comp {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).isEmpty) := Poly.comp Poly.list_empty hf

@[fun_prop] theorem poly_append_comp [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)

@[fun_prop] theorem poly_cons_comp {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) := Poly.comp Poly.list_cons (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_add {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_sub {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp Poly.nat_sub (Poly.pair hf hg)

@[fun_prop] theorem poly_nat_mul {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_and {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp Poly.bool_and (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_or {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp Poly.bool_or (Poly.pair hf hg)

@[fun_prop] theorem poly_bool_not {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !f x) := Poly.comp Poly.bool_not hf

end PolyHelpers

def rangeB (B : List Bool) (m : ℕ) : List ℕ := (List.range B.length).filter (fun i => decide (i < m))

theorem rangeB_poly0 : Poly (fun x : List Bool × ℕ => rangeB x.1 x.2) := by
  unfold rangeB
  exact Poly.list_filter (f := fun (x : List Bool × ℕ) (i : ℕ) => decide (i < x.2))
    (as := fun x => List.range x.1.length) (by fun_prop)
    (Poly.comp (f := fun xs : List Bool => List.range xs.length) (g := Prod.fst)
      Poly.list_indices Poly.fst)

@[fun_prop] theorem rangeB_poly {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => rangeB (f x) (g x)) :=
  Poly.comp rangeB_poly0 (Poly.pair hf hg)

theorem range_filter_lt (m : ℕ) : ∀ k, m ≤ k →
    (List.range k).filter (fun i => decide (i < m)) = List.range m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact List.filter_eq_self.2 (fun i hi => by simpa using List.mem_range.1 hi)
  | succ k hk ih =>
    rw [List.range_succ, List.filter_append, ih]
    simp; omega

theorem rangeB_eq {B : List Bool} {m : ℕ} (h : m ≤ B.length) : rangeB B m = List.range m :=
  range_filter_lt m B.length h

-- test
def testInc (x : (ℕ × ℕ) × Bool × ℕ) : Bool :=
  decide (x.1.1 = x.2.2 ∧ (x.2.1 = true ∨ x.1.2 + 1 = x.2.2)) && decide (x.1 = (3, x.2.2))

example : Poly testInc := by unfold testInc; fun_prop

end QECDecodingHardness.AllThree

end S_PolyBase

section S_CnotComp

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree

def sQR (rg : ℕ → List ℕ) (L : ℕ) : List SquareEdge :=
  ((rg L).flatMap (fun x => (rg (L + 1)).map (fun y => (false, (x, y))))) ++
  ((rg (L + 1)).flatMap (fun x =>
    if 0 < x ∧ x < L then (rg L).map (fun y => (true, (x, y))) else []))

def sXR (rg : ℕ → List ℕ) (L : ℕ) : List SquareVertex :=
  ((rg (L + 1)).flatMap (fun x => (rg (L + 1)).map (fun y => (x, y)))).filter
    (fun v => decide (0 < v.1 ∧ v.1 < L))

def detsR (rg : ℕ → List ℕ) (L : ℕ) : List CNOTDetector :=
  ([false, true] : List Bool).flatMap (fun a =>
    (sXR rg L).flatMap (fun v => (rg (2 * L - 1)).map (fun t => (a, v, t))))

abbrev FT := Bool × Bool × Bool × ℕ × ℕ × ℕ

def faultsT (rg : ℕ → List ℕ) (L : ℕ) : List FT :=
  ([false, true] : List Bool).flatMap (fun a =>
    ((sQR rg L).flatMap (fun e =>
      (rg (2 * L - 1)).map (fun t => (false, a, e.1, e.2.1, e.2.2, t)))) ++
    ((sXR rg L).flatMap (fun v =>
      (rg (2 * L - 2)).map (fun j => (true, a, false, v.1, v.2, j + 1)))))

def toF (f : FT) : CNOTFault :=
  if f.1 then Sum.inr (f.2.1, (f.2.2.2.1, f.2.2.2.2.1), f.2.2.2.2.2)
  else Sum.inl (f.2.1, (f.2.2.1, (f.2.2.2.1, f.2.2.2.2.1)), f.2.2.2.2.2)

def incB (L : ℕ) (d : CNOTDetector) (f : FT) : Bool :=
  if f.1 then
    decide ((d.1 = f.2.1 ∧ d.2.1.1 = f.2.2.2.1 ∧ d.2.1.2 = f.2.2.2.2.1 ∧
        (d.2.2 + 1 = f.2.2.2.2.2 ∨ d.2.2 = f.2.2.2.2.2)) ∨
      (f.2.1 = true ∧ d.1 = false ∧ f.2.2.2.2.2 = L - 1 ∧ d.2.1.1 = f.2.2.2.1 ∧
        d.2.1.2 = f.2.2.2.2.1 ∧ d.2.2 = L - 1))
  else
    decide (d.1 = f.2.1 ∧ d.2.2 = f.2.2.2.2.2 ∧
      ((f.2.2.1 = true ∧ d.2.1.1 = f.2.2.2.1 ∧
          (d.2.1.2 = f.2.2.2.2.1 ∨ d.2.1.2 = f.2.2.2.2.1 + 1)) ∨
        (f.2.2.1 = false ∧ d.2.1.2 = f.2.2.2.2.1 ∧
          (d.2.1.1 = f.2.2.2.1 ∨ d.2.1.1 = f.2.2.2.1 + 1))))

theorem incB_eq (L : ℕ) (d : CNOTDetector) (f : FT) :
    incB L d f = decide (cnotIncident L d (toF f)) := by
  obtain ⟨a', ⟨x', y'⟩, t'⟩ := d
  obtain ⟨k, a, b, x, y, t⟩ := f
  cases k
  · simp only [incB, toF, Bool.false_eq_true, if_false, inc_data]
  · simp only [incB, toF, if_true, inc_meas]

theorem sQR_range (L : ℕ) : sQR List.range L = surfaceQubits L := rfl
theorem sXR_range (L : ℕ) : sXR List.range L = surfaceXChecks L := rfl
theorem detsR_range (L : ℕ) : detsR List.range L = cnotDetectors L := rfl

theorem faultsT_map (L : ℕ) : (faultsT List.range L).map toF = cnotFaults L := by
  simp only [faultsT, cnotFaults, List.map_flatMap, List.map_append, List.map_map]
  rfl

section Agree
variable (rg : ℕ → List ℕ) (L : ℕ) (h : ∀ m, m ≤ 2 * L + 1 → rg m = List.range m)
include h

theorem sQR_agree : sQR rg L = surfaceQubits L := by
  simp only [sQR, h L (by omega), h (L + 1) (by omega)]; rfl
theorem sXR_agree : sXR rg L = surfaceXChecks L := by
  simp only [sXR, h (L + 1) (by omega)]; rfl
theorem detsR_agree : detsR rg L = cnotDetectors L := by
  simp only [detsR, sXR_agree rg L h, h (2 * L - 1) (by omega)]; rfl
theorem faultsT_agree : faultsT rg L = faultsT List.range L := by
  simp only [faultsT, sQR_agree rg L h, sXR_agree rg L h, h (2 * L - 1) (by omega),
    h (2 * L - 2) (by omega)]; rfl
end Agree

theorem detsR_poly : Poly (fun x : List Bool × ℕ => detsR (rangeB x.1) x.2) := by
  unfold detsR sXR; fun_prop

theorem faultsT_poly : Poly (fun x : List Bool × ℕ => faultsT (rangeB x.1) x.2) := by
  unfold faultsT sQR sXR; fun_prop

theorem incB_poly : Poly (fun x : ℕ × CNOTDetector × FT => incB x.1 x.2.1 x.2.2) := by
  unfold incB; fun_prop

end QECDecodingHardness.AllThree

end S_CnotComp

section S_CnotDec

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree

def findL (r : List Bool) : ℕ :=
  (rangeB r r.length).findIdx (fun k => decide (2 * (faultsT (rangeB r) (k + 1)).length = r.length))

def pairsOf (r : List Bool) (m : ℕ) : List (Bool × Bool) :=
  (rangeB r m).map (fun q => (r[2 * q]?.getD false, r[2 * q + 1]?.getD false))

def zsOf (r : List Bool) (L : ℕ) : List (FT × Bool × Bool) :=
  (faultsT (rangeB r) L).zip (pairsOf r (faultsT (rangeB r) L).length)

def weightOf (r : List Bool) (L : ℕ) : ℕ :=
  ((zsOf r L).filter (fun z => z.2.1 || z.2.2)).length

def suppZ (r : List Bool) (L : ℕ) : List FT :=
  ((zsOf r L).filter (fun z => z.2.2)).map (fun z => z.1)

def evenB (r : List Bool) (m : ℕ) : Bool :=
  !((rangeB r (m + 1)).filter (fun i => decide (2 * i = m))).isEmpty

def defectsOf (r : List Bool) (L : ℕ) : ℕ :=
  ((detsR (rangeB r) L).filter (fun c =>
    !evenB r ((suppZ r L).filter (fun f => incB L c f)).length)).length

def decT (r : List Bool) : Bool := decide (weightOf r (findL r + 1) ≤ defectsOf r (findL r + 1))

def tcnotDecoder (a : List Bool) : Bool := (a.head?.getD false) && decT a.tail

section PolyProofs

@[fun_prop] theorem faultsT_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => faultsT (rangeB (f x)) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => faultsT (rangeB x.1) x.2) (g := fun x => (f x, g x)) faultsT_poly (Poly.pair hf hg)

@[fun_prop] theorem detsR_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => detsR (rangeB (f x)) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => detsR (rangeB x.1) x.2) (g := fun x => (f x, g x)) detsR_poly (Poly.pair hf hg)

@[fun_prop] theorem incB_poly' {α : Type} [Coding α] {f : α → ℕ} {g : α → CNOTDetector}
    {h : α → FT} (hf : Poly f) (hg : Poly g) (hh : Poly h) :
    Poly (fun x => incB (f x) (g x) (h x)) :=
  Poly.comp (f := fun x : ℕ × CNOTDetector × FT => incB x.1 x.2.1 x.2.2) (g := fun x => (f x, g x, h x)) incB_poly (Poly.pair hf (Poly.pair hg hh))

theorem findL_poly : Poly findL := by unfold findL; fun_prop
@[fun_prop] theorem findL_poly' {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => findL (f x)) := Poly.comp (f := findL) (g := f) findL_poly hf

theorem zsOf_poly : Poly (fun x : List Bool × ℕ => zsOf x.1 x.2) := by
  unfold zsOf pairsOf; fun_prop
@[fun_prop] theorem zsOf_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => zsOf (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => zsOf x.1 x.2) (g := fun x => (f x, g x)) zsOf_poly (Poly.pair hf hg)

theorem weightOf_poly : Poly (fun x : List Bool × ℕ => weightOf x.1 x.2) := by
  unfold weightOf; fun_prop
@[fun_prop] theorem weightOf_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => weightOf (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => weightOf x.1 x.2) (g := fun x => (f x, g x)) weightOf_poly (Poly.pair hf hg)

theorem suppZ_poly : Poly (fun x : List Bool × ℕ => suppZ x.1 x.2) := by
  unfold suppZ; fun_prop
@[fun_prop] theorem suppZ_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => suppZ (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => suppZ x.1 x.2) (g := fun x => (f x, g x)) suppZ_poly (Poly.pair hf hg)

theorem evenB_poly : Poly (fun x : List Bool × ℕ => evenB x.1 x.2) := by
  unfold evenB; fun_prop
@[fun_prop] theorem evenB_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => evenB (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => evenB x.1 x.2) (g := fun x => (f x, g x)) evenB_poly (Poly.pair hf hg)

theorem defectsOf_poly : Poly (fun x : List Bool × ℕ => defectsOf x.1 x.2) := by
  unfold defectsOf; fun_prop
@[fun_prop] theorem defectsOf_poly' {α : Type} [Coding α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => defectsOf (f x) (g x)) :=
  Poly.comp (f := fun x : List Bool × ℕ => defectsOf x.1 x.2) (g := fun x => (f x, g x)) defectsOf_poly (Poly.pair hf hg)

theorem decT_poly : Poly decT := by
  have h1 : Poly (fun r : List Bool => findL r + 1) :=
    poly_nat_add (findL_poly' OAI.MetricKMedian.Binary.Automatic.Poly.identity)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const 1)
  unfold decT
  exact OAI.MetricKMedian.Binary.Automatic.Poly.nat_le_comp
    (weightOf_poly' OAI.MetricKMedian.Binary.Automatic.Poly.identity h1)
    (defectsOf_poly' OAI.MetricKMedian.Binary.Automatic.Poly.identity h1)

theorem tcnotDecoder_poly : Poly tcnotDecoder := by
  unfold tcnotDecoder
  exact poly_bool_and (OAI.MetricKMedian.Binary.Automatic.Poly.list_head false)
    (OAI.MetricKMedian.Binary.Automatic.Poly.comp (f := decT) (g := List.tail) decT_poly
      OAI.MetricKMedian.Binary.Automatic.Poly.list_tail)

end PolyProofs

end QECDecodingHardness.AllThree

end S_CnotDec

section S_CnotDecC

namespace QECDecodingHardness.AllThree
open Finset

theorem pairs_getElem? {β : Type} (l : List β) (f g : β → Bool) (i : ℕ) :
    (l.flatMap (fun a => [f a, g a]))[2*i]? = (l[i]?).map f ∧
    (l.flatMap (fun a => [f a, g a]))[2*i+1]? = (l[i]?).map g := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i
      rw [show 2 * (i+1) = 2*i+1+1 by ring, show 2*i+1+1+1 = 2*i+1+1+1 by rfl]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        List.getElem?_cons_succ]
      exact h

theorem pairs_length {β : Type} (l : List β) (f g : β → Bool) :
    (l.flatMap (fun a => [f a, g a])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem card_univ_filter_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).card = ((List.finRange n).filter (fun x => decide (p x))).length := by
  rw [Fin.univ_def]; rfl

theorem finRange_map_get' {β : Type} (l : List β) : (List.finRange l.length).map l.get = l := by
  rw [← List.ofFn_eq_map, List.ofFn_get]

theorem cnotFaults_length_lt (L : ℕ) : (cnotFaults L).length < (cnotFaults (L+1)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (cnotFaults_nodup L),
    ← List.toFinset_card_of_nodup (cnotFaults_nodup (L+1))]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨Sum.inl (false, (false, (0,0)), 2*L-1), ?_, ?_⟩
    · simp only [List.mem_toFinset, mem_cnotFaults_data]; simp; omega
    · simp only [List.mem_toFinset, mem_cnotFaults_data]; simp; omega
  · intro f hf
    simp only [List.mem_toFinset] at hf ⊢
    rcases f with ⟨a, ⟨b, x, y⟩, t⟩ | ⟨a, ⟨x, y⟩, j⟩
    · rw [mem_cnotFaults_data] at hf ⊢
      cases b <;> simp only [true_and, false_and, or_false, false_or, Bool.false_eq_true,
        reduceCtorEq] at hf ⊢ <;> omega
    · rw [mem_cnotFaults_meas] at hf ⊢; omega

theorem cnotFaults_length_mono : StrictMono (fun L => (cnotFaults L).length) :=
  strictMono_nat_of_lt_succ cnotFaults_length_lt

theorem cnotFaults_length_ge (L : ℕ) (hL : 1 ≤ L) : L + 3 ≤ (cnotFaults L).length := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | h
    · decide
    · have := ih h; have := cnotFaults_length_lt L; omega

theorem findL_eq (L : ℕ) (hL : 1 ≤ L) (r : List Bool) (hr : r.length = 2 * (cnotFaults L).length) :
    findL r = L - 1 := by
  have hnF := cnotFaults_length_ge L hL
  have hlen : ∀ k, k + 1 ≤ L → (faultsT (rangeB r) (k+1)).length = (cnotFaults (k+1)).length := by
    intro k hk
    rw [faultsT_agree _ _ (fun m hm => rangeB_eq (by omega)), ← faultsT_map, List.length_map]
  unfold findL
  rw [rangeB_eq le_rfl, List.findIdx_eq (by simp; omega)]
  refine ⟨?_, ?_⟩
  · simp only [List.getElem_range]
    rw [decide_eq_true_iff, hlen _ (by omega), hr, Nat.sub_add_cancel hL]
  · intro j hj
    simp only [List.getElem_range, decide_eq_false_iff_not]
    rw [hlen _ (by omega), hr]
    have := cnotFaults_length_mono (show j+1 < L by omega)
    simp only at this
    omega

theorem evenB_eq (r : List Bool) (m : ℕ) (h : m + 1 ≤ r.length) : evenB r m = decide (Even m) := by
  unfold evenB
  rw [rangeB_eq h, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    List.mem_range, decide_eq_true_eq, not_forall, not_not]
  constructor
  · rintro ⟨i, -, hi⟩; exact ⟨i, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by omega, by omega⟩

theorem zip_finRange {β γ : Type} {n : ℕ} (l : List β) (hl : l.length = n) (g : Fin n → γ) :
    l.zip ((List.finRange n).map g) =
      (List.finRange n).map (fun q => (l[q.val]'(hl ▸ q.2), g q)) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2; simp

theorem bit_pair_ne_zero (x : LocalFault) :
    decide (x ≠ 0) = (decide (x.1 = 1) || decide (x.2 = 1)) := by
  obtain ⟨a, b⟩ := x; revert a b; decide

theorem bit_mul_ite (x y : Bit) (p : Prop) [Decidable p] :
    (0 : Bit) * x + (if p then (1 : Bit) else 0) * y = if (y = 1 ∧ p) then 1 else 0 := by
  by_cases hp : p <;> simp only [hp, if_true, if_false, and_true, and_false, one_mul, zero_mul,
    add_zero, zero_add, mul_zero]
  revert y; decide

section Correct
variable (L : ℕ) (hL : 1 ≤ L)
include hL

theorem decT_correct (e : Error (transversalCNOTZ L)) :
    decT (encodeError e) =
      decide (errorWeight e ≤ (univ.filter (fun c => syndrome _ e c = 1)).card) := by
  classical
  set nF := (cnotFaults L).length with hnF
  set r := encodeError e with hr_def
  have hr : r.length = 2 * nF := by
    simp only [hr_def, encodeError]; rw [pairs_length]; simp [transversalCNOTZ, systemOfLists, nF]
  have hge := cnotFaults_length_ge L hL
  have hfind : findL r + 1 = L := by rw [findL_eq L hL r hr]; omega
  have hag : ∀ m, m ≤ 2 * L + 1 → rangeB r m = List.range m := fun m hm => rangeB_eq (by omega)
  set FT' := faultsT List.range L with hFT'
  have hFTlen : FT'.length = nF := by rw [hFT', ← List.length_map (f := toF), faultsT_map]
  have hFTget : ∀ (q : ℕ) (h : q < FT'.length), toF FT'[q] = (cnotFaults L)[q]'(by omega) := by
    intro q h
    have := List.getElem_of_eq (faultsT_map L) (show q < (FT'.map toF).length by simpa using h)
    simpa using this
  set b1 : Fin nF → Bool := fun q => decide ((e q).1 = 1)
  set b2 : Fin nF → Bool := fun q => decide ((e q).2 = 1)
  have hpair : ∀ q : Fin nF, r[2 * q.val]?.getD false = b1 q ∧ r[2 * q.val + 1]?.getD false = b2 q := by
    intro q
    obtain ⟨h1, h2⟩ := pairs_getElem? (List.finRange nF) b1 b2 q.val
    have hq : (List.finRange nF)[q.val]? = some q := by simp
    refine ⟨?_, ?_⟩
    · show (encodeError e)[2 * q.val]?.getD false = _
      unfold encodeError
      erw [h1, hq]; rfl
    · show (encodeError e)[2 * q.val + 1]?.getD false = _
      unfold encodeError
      erw [h2, hq]; rfl
  have hpairs : pairsOf r nF = (List.finRange nF).map (fun q => (b1 q, b2 q)) := by
    unfold pairsOf
    rw [rangeB_eq (by omega)]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      have := hpair ⟨i, by simpa using h2⟩
      rw [this.1, this.2]; rfl
  have hzs : zsOf r L = (List.finRange nF).map (fun q => (FT'[q.val]'(by omega), b1 q, b2 q)) := by
    unfold zsOf
    rw [faultsT_agree _ _ hag, ← hFT', show pairsOf r FT'.length = pairsOf r nF by rw [hFTlen],
      hpairs, zip_finRange FT' hFTlen]
  -- weight
  have hw : weightOf r L = errorWeight e := by
    rw [errorWeight, errorSupport, card_univ_filter_fin]
    unfold weightOf
    rw [hzs, List.filter_map, List.length_map]
    exact congrArg List.length (List.filter_congr (fun q _ => (bit_pair_ne_zero (e q)).symm))
  -- defects
  have hsupp : suppZ r L = ((List.finRange nF).filter b2).map (fun q => FT'[q.val]'(by omega)) := by
    unfold suppZ
    rw [hzs, List.filter_map, List.map_map]
    rfl
  let cnt : CNOTDetector → ℕ := fun d =>
    ((List.finRange nF).filter (fun q => b2 q && decide (cnotIncident L d ((cnotFaults L)[q.val])))).length
  have hcnt : ∀ d, ((suppZ r L).filter (fun f => incB L d f)).length = cnt d := by
    intro d
    rw [hsupp, List.filter_map, List.length_map, List.filter_filter]
    refine congrArg List.length (List.filter_congr ?_)
    intro q _
    simp only [Function.comp, incB_eq, hFTget]
    rw [Bool.and_comm]
  have hcntle : ∀ d, cnt d ≤ nF := fun d => by
    refine le_trans (List.length_filter_le _ _) ?_; simp
  have hdef : defectsOf r L = ((cnotDetectors L).filter (fun d => !decide (Even (cnt d)))).length := by
    unfold defectsOf
    rw [detsR_agree _ _ hag]
    refine congrArg List.length (List.filter_congr ?_)
    intro d _
    rw [hcnt, evenB_eq _ _ (by have := hcntle d; omega)]
  have hsyn : ∀ c : Fin (cnotDetectors L).length,
      decide (syndrome (transversalCNOTZ L) e c = 1) = !decide (Even (cnt ((cnotDetectors L).get c))) := by
    intro c
    have hs : syndrome (transversalCNOTZ L) e c = ∑ q : Fin nF,
        (if ((e q).2 = 1 ∧ cnotIncident L ((cnotDetectors L).get c) ((cnotFaults L).get q))
          then (1 : Bit) else 0) :=
      Finset.sum_congr rfl (fun q _ => bit_mul_ite _ _ _)
    rw [hs, Finset.sum_boole, card_univ_filter_fin]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine (ZMod.natCast_eq_one_iff_odd).trans ?_
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_even_iff_odd]
    have : ((List.finRange nF).filter (fun q => decide ((e q).2 = 1 ∧
        cnotIncident L ((cnotDetectors L).get c) ((cnotFaults L).get q)))).length =
        cnt ((cnotDetectors L).get c) := by
      refine congrArg List.length (List.filter_congr ?_)
      intro q _
      simp only [b2, Bool.decide_and]; rfl
    convert Iff.rfl using 2
    exact this.symm
  have hrhs : (univ.filter (fun c => syndrome (transversalCNOTZ L) e c = 1)).card =
      ((cnotDetectors L).filter (fun d => !decide (Even (cnt d)))).length := by
    rw [card_univ_filter_fin]
    conv_rhs => rw [← finRange_map_get' (cnotDetectors L)]
    rw [List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr ?_)
    intro c _
    exact hsyn c
  unfold decT
  rw [hfind, hw, hdef, hrhs]

end Correct

end QECDecodingHardness.AllThree

end S_CnotDecC

section S_CnotCorr

namespace QECDecodingHardness.AllThree
open Finset Lay PricingWithTips

theorem tcnot_answer (L : ℕ) (hL : 1 ≤ L) (σ : Syndrome (transversalCNOTZ L)) (a : List Bool)
    (h : MinimumAnswer (transversalCNOTZ L) σ a) :
    tcnotDecoder a = true ↔ ∃ e : Error (transversalCNOTZ L), Allowed _ e ∧ syndrome _ e = σ ∧
      errorWeight e ≤ (univ.filter (fun c => σ c = 1)).card := by
  rcases h with ⟨rfl, hno⟩ | ⟨e, ⟨hA, hs, hmin⟩, rfl⟩
  · simp only [tcnotDecoder, List.head?_cons, Option.getD_some, Bool.false_and,
      Bool.false_eq_true, false_iff]
    rintro ⟨e, hA, hs, -⟩; exact hno ⟨e, hA, hs⟩
  · simp only [tcnotDecoder, List.head?_cons, Option.getD_some, Bool.true_and, List.tail_cons]
    rw [decT_correct L hL e, hs, decide_eq_true_iff]
    constructor
    · intro hw; exact ⟨e, hA, hs, hw⟩
    · rintro ⟨e', hA', hs', hw'⟩; exact le_trans (hmin e' hA' hs') hw'

theorem cnotSyn_eq_one (L : ℕ) (D : Finset CNOTDetector) (c : Fin (cnotDetectors L).length) :
    cnotSyn L D c = 1 ↔ (cnotDetectors L).get c ∈ D := by
  classical
  unfold cnotSyn
  split_ifs with h
  · simp only [true_iff]; exact h
  · simp only [h, iff_false]; decide

theorem card_cnotSyn (L : ℕ) (D : Finset CNOTDetector) (hD : ∀ d ∈ D, d ∈ cnotDetectors L) :
    (univ.filter (fun c => cnotSyn L D c = 1)).card = D.card := by
  classical
  have hinj : Function.Injective (fun c : Fin (cnotDetectors L).length => (cnotDetectors L).get c) :=
    fun a b h => (List.Nodup.get_inj_iff (cnotDetectors_nodup L)).1 h
  rw [← card_image_of_injective _ hinj]
  congr 1
  ext d
  simp only [mem_image, mem_filter, mem_univ, true_and, cnotSyn_eq_one]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hd
    obtain ⟨c, hc⟩ := List.get_of_mem (hD d hd)
    exact ⟨c, hc ▸ hd, hc⟩

theorem tcnot_answer' (L : ℕ) (hL : 1 ≤ L) (D : Finset CNOTDetector)
    (hsub : ∀ d ∈ D, d ∈ cnotDetectors L) (a : List Bool)
    (h : MinimumAnswer (transversalCNOTZ L) (cnotSyn L D) a) :
    tcnotDecoder a = true ↔ ∃ e : Error (transversalCNOTZ L), Allowed _ e ∧
      syndrome _ e = cnotSyn L D ∧ errorWeight e ≤ D.card := by
  refine (tcnot_answer L hL _ a h).trans
    (exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_)
  have hc := card_cnotSyn L D hsub
  constructor
  · intro h1; refine h1.trans (le_of_eq ?_); exact hc
  · intro h1; refine h1.trans (le_of_eq ?_); exact hc.symm

noncomputable def gC (I : ThreeDMInstance) : DecodingInstance .transversalCNOTZ :=
  ⟨8 * I.1 ^ 3 + 8 * I.1 + 7, cnotSyn (LL I.1 (I.1 ^ 3)) (Dset I.1 (I.1 ^ 3) (slotsOf I))⟩

theorem Dset_zero (P : Finset Slot) (hP : P = ∅) : Dset 0 0 P = ∅ := by
  classical
  ext δ
  simp only [Dset, mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  intro _ h
  rcases h with ⟨F, e, j, he, -⟩ | ⟨F, p, hp, -⟩
  · omega
  · rw [hP] at hp; simp at hp

theorem gC_correct (I : ThreeDMInstance) (a : List Bool)
    (h : MinimumAnswer (familySystem .transversalCNOTZ (gC I).1) (gC I).2 a) :
    tcnotDecoder a = true ↔ ThreeDMYes I := by
  obtain ⟨n, E⟩ := I
  have hL : 1 ≤ LL n (n ^ 3) := by simp only [LL]; omega
  change MinimumAnswer (transversalCNOTZ (LL n (n ^ 3)))
    (cnotSyn (LL n (n ^ 3)) (Dset n (n ^ 3) (slotsOf ⟨n, E⟩))) a at h
  have hsub : ∀ d ∈ Dset n (n ^ 3) (slotsOf ⟨n, E⟩), d ∈ cnotDetectors (LL n (n ^ 3)) := by
    intro d hd
    classical
    simp only [Dset, mem_filter, List.mem_toFinset] at hd
    exact hd.1
  rw [tcnot_answer' _ hL _ hsub _ h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hP : slotsOf ⟨0, E⟩ = ∅ := by
      ext p; simp only [mem_slotsOf, Finset.notMem_empty, iff_false]
      rintro ⟨a, -⟩; exact a.elim0
    have hD : Dset 0 (0 ^ 3) (slotsOf ⟨0, E⟩) = ∅ := Dset_zero _ hP
    rw [hD]
    refine iff_of_true ?_ ?_
    · refine ⟨fun _ => 0, Or.inr (fun _ => rfl), ?_, ?_⟩
      · funext c
        simp [syndrome, cnotSyn]
      · simp [errorWeight, errorSupport]
    · exact ⟨⟨fun b => b.elim0, fun b => b.elim0, fun b => b.elim0⟩, fun b => b.elim0,
        fun b => b.elim0⟩
  · exact (tcnot_layout_core (slotHyp_of ⟨n, E⟩ hn) (Nat.one_le_pow _ _ hn)).trans (ec_iff_3dm _)

end QECDecodingHardness.AllThree

end S_CnotCorr

section S_Enc

open OAI.MetricKMedian.Binary.Automatic

namespace QECDecodingHardness.AllThree
open Lay

def nOf (w : List Bool) : ℕ := w.findIdx (fun b => !b)

def bigB (w : List Bool) : List Bool := (List.replicate 17 false).flatMap (fun _ => w)

def tbit (w : List Bool) (n a s d : ℕ) : Bool := (w.drop (n + 1))[a * n * n + s * n + d]?.getD false

def triplesL (w : List Bool) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (rangeB w n).flatMap (fun a => (rangeB w n).flatMap (fun s => (rangeB w n).map (fun d => (a, s, d))))

def slotsL (w : List Bool) (n : ℕ) : List Slot :=
  ((triplesL w n).filter (fun t => tbit w n t.1 t.2.1 t.2.2)).map
    (fun t => (t.1 * n * n + t.2.1 * n + t.2.2, t.1, t.2.1, t.2.2))

def linesF (B : List Bool) (n : ℕ) (F : Fam) : List CNOTDetector :=
  (rangeB B n).flatMap (fun e => (rangeB B (2 * (n * n * n) - 1)).map (fun j => lpt n (n * n * n) F e j))

def wiresF (B : List Bool) (n : ℕ) (Pl : List Slot) (F : Fam) : List CNOTDetector :=
  Pl.flatMap (fun p => (rangeB B (wlen F p)).map (fun j => wpt n (n * n * n) F p j))

def dList (B : List Bool) (n : ℕ) (Pl : List Slot) : List CNOTDetector :=
  linesF B n .A ++ linesF B n .B ++ linesF B n .C ++
    wiresF B n Pl .A ++ wiresF B n Pl .B ++ wiresF B n Pl .C

def memB (Dl : List CNOTDetector) (d : CNOTDetector) : Bool :=
  !(Dl.filter (fun d' => decide (d' = d))).isEmpty

def encOut (L : ℕ) (B : List Bool) (Dl : List CNOTDetector) : List Bool :=
  (rangeB B (L - 1)).map (fun _ => true) ++ [false] ++
    (faultsT (rangeB B) L).map (fun _ => true) ++ [false] ++
    (detsR (rangeB B) L).map (fun _ => true) ++ [false] ++
    (detsR (rangeB B) L).flatMap (fun d => (faultsT (rangeB B) L).flatMap (fun f => [false, incB L d f])) ++
    (detsR (rangeB B) L).map (fun d => memB Dl d)

def Gw (w : List Bool) : List Bool :=
  encOut (8 * (nOf w * nOf w * nOf w) + 8 * nOf w + 8) (bigB w)
    (dList (bigB w) (nOf w) (slotsL w (nOf w)))

section PolyProofs

theorem nOf_poly : Poly nOf := by unfold nOf; fun_prop
theorem bigB_poly : Poly bigB := by unfold bigB; fun_prop

theorem tbit_poly : Poly (fun x : List Bool × ℕ × ℕ × ℕ × ℕ => tbit x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold tbit; fun_prop
@[fun_prop] theorem tbit_poly' {α : Type} [Coding α] {w : α → List Bool} {n a s d : α → ℕ}
    (hw : Poly w) (hn : Poly n) (ha : Poly a) (hs : Poly s) (hd : Poly d) :
    Poly (fun x => tbit (w x) (n x) (a x) (s x) (d x)) :=
  Poly.comp (f := fun x : List Bool × ℕ × ℕ × ℕ × ℕ => tbit x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun x => (w x, n x, a x, s x, d x)) tbit_poly
    (Poly.pair hw (Poly.pair hn (Poly.pair ha (Poly.pair hs hd))))

theorem slotsL_poly : Poly (fun x : List Bool × ℕ => slotsL x.1 x.2) := by
  unfold slotsL triplesL; fun_prop

theorem linesF_poly (F : Fam) : Poly (fun x : List Bool × ℕ => linesF x.1 x.2 F) := by
  cases F <;> (unfold linesF lpt; simp only [patch, lineLo, LL, xe]; fun_prop)

theorem wiresF_poly (F : Fam) :
    Poly (fun x : List Bool × ℕ × List Slot => wiresF x.1 x.2.1 x.2.2 F) := by
  cases F <;> (unfold wiresF wpt wlen endPt; simp only [patch, lam, LL, xe, xv, vt, elem]; fun_prop)

theorem dList_poly : Poly (fun x : List Bool × ℕ × List Slot => dList x.1 x.2.1 x.2.2) := by
  have hA := linesF_poly .A
  have hB := linesF_poly .B
  have hC := linesF_poly .C
  have wA := wiresF_poly .A
  have wB := wiresF_poly .B
  have wC := wiresF_poly .C
  have h1 : Poly (fun x : List Bool × ℕ × List Slot => linesF x.1 x.2.1 .A) :=
    Poly.comp (f := fun y : List Bool × ℕ => linesF y.1 y.2 .A) (g := fun x : List Bool × ℕ × List Slot => (x.1, x.2.1)) hA (by fun_prop)
  have h2 : Poly (fun x : List Bool × ℕ × List Slot => linesF x.1 x.2.1 .B) :=
    Poly.comp (f := fun y : List Bool × ℕ => linesF y.1 y.2 .B) (g := fun x : List Bool × ℕ × List Slot => (x.1, x.2.1)) hB (by fun_prop)
  have h3 : Poly (fun x : List Bool × ℕ × List Slot => linesF x.1 x.2.1 .C) :=
    Poly.comp (f := fun y : List Bool × ℕ => linesF y.1 y.2 .C) (g := fun x : List Bool × ℕ × List Slot => (x.1, x.2.1)) hC (by fun_prop)
  unfold dList
  exact poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_append_comp h1 h2) h3) wA) wB) wC

theorem memB_poly : Poly (fun x : List CNOTDetector × CNOTDetector => memB x.1 x.2) := by
  unfold memB; fun_prop

@[fun_prop] theorem memB_poly' {α : Type} [Coding α] {f : α → List CNOTDetector} {g : α → CNOTDetector}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => memB (f x) (g x)) :=
  Poly.comp (f := fun x : List CNOTDetector × CNOTDetector => memB x.1 x.2) (g := fun x => (f x, g x))
    memB_poly (Poly.pair hf hg)

theorem encOut_poly : Poly (fun x : ℕ × List Bool × List CNOTDetector => encOut x.1 x.2.1 x.2.2) := by
  unfold encOut; fun_prop

theorem Gw_poly : Poly Gw := by
  have hn := nOf_poly
  have hB := bigB_poly
  have hS : Poly (fun w : List Bool => slotsL w (nOf w)) :=
    Poly.comp (f := fun x : List Bool × ℕ => slotsL x.1 x.2) (g := fun w => (w, nOf w)) slotsL_poly
      (Poly.pair Poly.identity hn)
  have hD : Poly (fun w : List Bool => dList (bigB w) (nOf w) (slotsL w (nOf w))) :=
    Poly.comp (f := fun x : List Bool × ℕ × List Slot => dList x.1 x.2.1 x.2.2)
      (g := fun w => (bigB w, nOf w, slotsL w (nOf w))) dList_poly
      (Poly.pair hB (Poly.pair hn hS))
  have hL : Poly (fun w : List Bool => 8 * (nOf w * nOf w * nOf w) + 8 * nOf w + 8) := by fun_prop
  unfold Gw
  exact Poly.comp (f := fun x : ℕ × List Bool × List CNOTDetector => encOut x.1 x.2.1 x.2.2)
    (g := fun w => (8 * (nOf w * nOf w * nOf w) + 8 * nOf w + 8, bigB w,
      dList (bigB w) (nOf w) (slotsL w (nOf w)))) encOut_poly (Poly.pair hL (Poly.pair hB hD))

end PolyProofs

end QECDecodingHardness.AllThree

end S_Enc

section S_EncC

namespace QECDecodingHardness.AllThree
open Lay Finset PricingWithTips

theorem getElem?_flatMap_uniform {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hm : ∀ a, (f a).length = m) (i j : ℕ) (hj : j < m) :
    (l.flatMap f)[i * m + j]? = (l[i]?).bind (fun a => (f a)[j]?) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hm]; omega)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hm]; nlinarith), hm]
      rw [show (i + 1) * m + j - m = i * m + j by rw [Nat.succ_mul]; omega, ih]
      simp

def tbl (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap (fun b =>
    (List.finRange n).flatMap (fun s => (List.finRange n).map (fun d => E b s d)))

theorem encode3DM_eq (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) :
    encodeThreeDMInstance ⟨n, E⟩ = List.replicate n true ++ false :: tbl n E := by
  simp [encodeThreeDMInstance, tbl]

theorem tbl_length (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : (tbl n E).length = n * n * n := by
  simp [tbl, List.length_flatMap, List.sum_replicate]; ring

theorem tbl_get (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) (a s d : Fin n) :
    (tbl n E)[a.val * n * n + s.val * n + d.val]? = some (E a s d) := by
  have hn : 0 < n := by have := a.2; omega
  unfold tbl
  rw [show a.val * n * n + s.val * n + d.val = a.val * (n * n) + (s.val * n + d.val) by ring,
    getElem?_flatMap_uniform _ _ (n * n) (fun b => by simp) _ _ (by nlinarith [s.2, d.2])]
  have ha : (List.finRange n)[a.val]? = some a := by simp
  have hs : (List.finRange n)[s.val]? = some s := by simp
  rw [ha, Option.bind_some, getElem?_flatMap_uniform _ _ n (fun b => by simp) _ _ d.2, hs,
    Option.bind_some]
  simp

theorem findIdx_rep (k : ℕ) (t : List Bool) :
    (List.replicate k true ++ false :: t).findIdx (fun b => !b) = k := by
  induction k with
  | zero => rw [List.replicate_zero, List.nil_append, List.findIdx_cons]; rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl

theorem nOf_eq (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) : nOf (encodeThreeDMInstance ⟨n, E⟩) = n := by
  rw [encode3DM_eq]; exact findIdx_rep n _

theorem w_length (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) :
    (encodeThreeDMInstance ⟨n, E⟩).length = n + 1 + n * n * n := by
  rw [encode3DM_eq]; simp [tbl_length]; ring

theorem tbit_eq (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) (a s d : Fin n) :
    tbit (encodeThreeDMInstance ⟨n, E⟩) n a s d = E a s d := by
  unfold tbit
  have hw : encodeThreeDMInstance ⟨n, E⟩ = (List.replicate n true ++ [false]) ++ tbl n E := by
    rw [encode3DM_eq]; simp
  rw [hw, List.drop_left' (by simp), tbl_get]; rfl

theorem memB_eq (Dl : List CNOTDetector) (d : CNOTDetector) : memB Dl d = decide (d ∈ Dl) := by
  unfold memB
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    decide_eq_true_eq, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨d', h, rfl⟩; exact h
  · intro h; exact ⟨d, h, rfl⟩

theorem flatMap_finRange_get {α β : Type} (l : List α) (h : α → List β) :
    (List.finRange l.length).flatMap (fun c => h (l.get c)) = l.flatMap h := by
  conv_rhs => rw [← finRange_map_get' l]
  rw [List.flatMap_map]

theorem map_finRange_get {α β : Type} (l : List α) (h : α → β) :
    (List.finRange l.length).map (fun c => h (l.get c)) = l.map h := by
  conv_rhs => rw [← finRange_map_get' l]
  rw [List.map_map]; rfl

theorem decide_ite_bit (p : Prop) [Decidable p] :
    decide ((if p then (1 : Bit) else 0) = 1) = decide p := by
  by_cases hp : p <;> simp [hp]

theorem encOut_eq (k : ℕ) (B : List Bool) (hB : ∀ m, m ≤ 2 * (k + 1) + 1 → rangeB B m = List.range m)
    (Dl : List CNOTDetector) (D : Finset CNOTDetector)
    (hD : ∀ d ∈ cnotDetectors (k + 1), d ∈ Dl ↔ d ∈ D) :
    encOut (k + 1) B Dl = encodeDecodingInstance (f := .transversalCNOTZ) ⟨k, cnotSyn (k + 1) D⟩ := by
  classical
  have hF := faultsT_agree (rangeB B) (k + 1) hB
  have hDt := detsR_agree (rangeB B) (k + 1) hB
  have hFl : (faultsT List.range (k + 1)).length = (cnotFaults (k + 1)).length := by
    rw [← faultsT_map, List.length_map]
  unfold encOut encodeDecodingInstance
  simp only [familySystem, transversalCNOTZ, systemOfLists]
  rw [hF, hDt, hB (k + 1 - 1) (by omega)]
  simp only [List.map_const', List.length_range, Nat.add_sub_cancel, hFl]
  congr 1
  · -- table
    congr 1
    rw [← flatMap_finRange_get (cnotDetectors (k + 1))]
    apply List.flatMap_congr
    intro c _
    have : ∀ q : Fin (cnotFaults (k + 1)).length,
        [decide ((0 : Bit) = 1), decide ((if cnotIncident (k + 1) ((cnotDetectors (k + 1)).get c)
          ((cnotFaults (k + 1)).get q) then (1 : Bit) else 0) = 1)] =
        (fun f => [false, decide (cnotIncident (k + 1) ((cnotDetectors (k + 1)).get c) f)])
          ((cnotFaults (k + 1)).get q) := by
      intro q; rw [decide_ite_bit]; rfl
    symm
    calc _ = (List.finRange (cnotFaults (k + 1)).length).flatMap (fun q =>
          (fun f => [false, decide (cnotIncident (k + 1) ((cnotDetectors (k + 1)).get c) f)])
            ((cnotFaults (k + 1)).get q)) := List.flatMap_congr (fun q _ => this q)
      _ = _ := by
        refine (flatMap_finRange_get (cnotFaults (k + 1))
          (fun f => [false, decide (cnotIncident (k + 1) ((cnotDetectors (k + 1)).get c) f)])).trans ?_
        rw [← faultsT_map, List.flatMap_map]
        apply List.flatMap_congr
        intro f _
        simp only [Function.comp, incB_eq]
  · -- syndrome
    rw [← map_finRange_get (cnotDetectors (k + 1))]
    apply List.map_congr_left
    intro c _
    rw [memB_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hD _ (List.get_mem _ _),
      cnotSyn_eq_one]

theorem Fam_exists {Q : Fam → Prop} : (∃ F, Q F) ↔ Q .A ∨ Q .B ∨ Q .C := by
  constructor
  · rintro ⟨F, h⟩; cases F <;> simp [h]
  · rintro (h | h | h) <;> exact ⟨_, h⟩

section Mem
variable (n : ℕ) (B : List Bool)
  (hB : ∀ m, m ≤ 2 * (8 * (n * n * n) + 8 * n + 8) + 1 → rangeB B m = List.range m)
include hB

theorem mem_linesF (F : Fam) (d : CNOTDetector) :
    d ∈ linesF B n F ↔ ∃ e j, e < n ∧ j + 1 < 2 * (n * n * n) ∧ d = lpt n (n * n * n) F e j := by
  unfold linesF
  rw [hB n (by omega), hB (2 * (n * n * n) - 1) (by omega)]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨e, he, j, hj, rfl⟩; exact ⟨e, j, he, by omega, rfl⟩
  · rintro ⟨e, j, he, hj, rfl⟩; exact ⟨e, he, j, by omega, rfl⟩

theorem mem_wiresF (Pl : List Slot) (F : Fam)
    (hb : ∀ p ∈ Pl, p.1 < n * n * n ∧ elem F p < n) (d : CNOTDetector) :
    d ∈ wiresF B n Pl F ↔ ∃ p ∈ Pl, ∃ j < wlen F p, d = wpt n (n * n * n) F p j := by
  unfold wiresF
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, j, hj, rfl⟩
    have := hb p hp
    rw [hB _ (by simp only [wlen]; omega), List.mem_range] at hj
    exact ⟨p, hp, j, hj, rfl⟩
  · rintro ⟨p, hp, j, hj, rfl⟩
    have := hb p hp
    refine ⟨p, hp, j, ?_, rfl⟩
    rw [hB _ (by simp only [wlen]; omega), List.mem_range]; exact hj

theorem mem_dList (Pl : List Slot) (P : Finset Slot) (hPl : ∀ p, p ∈ Pl ↔ p ∈ P)
    (hb : ∀ p ∈ P, p.1 < n * n * n ∧ p.2.1 < n ∧ p.2.2.1 < n ∧ p.2.2.2 < n) (d : CNOTDetector) :
    d ∈ dList B n Pl ↔ InD n (n * n * n) P d := by
  have hb' : ∀ F, ∀ p ∈ Pl, p.1 < n * n * n ∧ elem F p < n := by
    intro F p hp
    obtain ⟨h1, h2, h3, h4⟩ := hb p ((hPl p).1 hp)
    cases F <;> exact ⟨h1, by simp only [elem]; assumption⟩
  have hw : ∀ F, (∃ p ∈ Pl, ∃ j < wlen F p, d = wpt n (n * n * n) F p j) ↔
      ∃ p ∈ P, OnWire n (n * n * n) F p d := by
    intro F
    constructor
    · rintro ⟨p, hp, j, hj, rfl⟩
      exact ⟨p, (hPl p).1 hp, wpt_on n _ F p (hb' F p hp).1 (hb' F p hp).2 j hj⟩
    · rintro ⟨p, hp, hon⟩
      have hp' := (hPl p).2 hp
      obtain ⟨j, hj, rfl⟩ := on_wpt n _ F p (hb' F p hp').1 (hb' F p hp').2 d hon
      exact ⟨p, hp', j, hj, rfl⟩
  unfold dList InD
  simp only [List.mem_append, mem_linesF n B hB, mem_wiresF n B hB Pl _ (hb' _), hw]
  rw [Fam_exists, Fam_exists]
  simp only [or_assoc]

end Mem

theorem mem_slotsL (n : ℕ) (E : Fin n → Fin n → Fin n → Bool) (p : Slot) :
    p ∈ slotsL (encodeThreeDMInstance ⟨n, E⟩) n ↔ p ∈ slotsOf ⟨n, E⟩ := by
  rw [mem_slotsOf]
  unfold slotsL triplesL
  rw [rangeB_eq (by rw [w_length]; omega)]
  simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ⟨⟨a', ha, s', hs, d', hd, rfl⟩, ht⟩, rfl⟩
    refine ⟨⟨a', ha⟩, ⟨s', hs⟩, ⟨d', hd⟩, ?_, ?_⟩
    · rw [← tbit_eq n E ⟨a', ha⟩ ⟨s', hs⟩ ⟨d', hd⟩]; exact ht
    · simp only [slotIdx]; ring_nf
  · rintro ⟨a, s, d, he, rfl⟩
    refine ⟨(a.val, s.val, d.val), ⟨⟨a, a.2, s, s.2, d, d.2, rfl⟩, ?_⟩, ?_⟩
    · simp only; rw [tbit_eq]; exact he
    · simp only [slotIdx]; ring_nf

theorem bigB_length (w : List Bool) : (bigB w).length = 17 * w.length := by
  simp [bigB]; omega

theorem Gw_correct (I : ThreeDMInstance) : Gw (encodeThreeDMInstance I) = encodeDecodingInstance (gC I) := by
  obtain ⟨n, E⟩ := I
  have hwl := w_length n E
  have hN : n ^ 3 = n * n * n := by ring
  unfold Gw
  rw [nOf_eq]
  have e1 : 8 * (n * n * n) + 8 * n + 8 = (8 * (n * n * n) + 8 * n + 7) + 1 := rfl
  rw [e1]
  change _ = encodeDecodingInstance (f := .transversalCNOTZ) ⟨8 * n ^ 3 + 8 * n + 7,
    cnotSyn (8 * n ^ 3 + 8 * n + 7 + 1) (Dset n (n ^ 3) (slotsOf ⟨n, E⟩))⟩
  rw [hN]
  have hB : ∀ m, m ≤ 2 * (8 * (n * n * n) + 8 * n + 7 + 1) + 1 →
      rangeB (bigB (encodeThreeDMInstance ⟨n, E⟩)) m = List.range m := by
    intro m hm; apply rangeB_eq; rw [bigB_length, hwl]; omega
  apply encOut_eq _ _ hB
  intro d hd
  classical
  have hb : ∀ p ∈ slotsOf ⟨n, E⟩, p.1 < n * n * n ∧ p.2.1 < n ∧ p.2.2.1 < n ∧ p.2.2.2 < n := by
    intro p hp
    obtain ⟨a, s, d, -, rfl⟩ := (mem_slotsOf _ p).1 hp
    exact ⟨hN ▸ slotIdx_lt _ _ _ _ a.2 s.2 d.2, a.2, s.2, d.2⟩
  rw [mem_dList n _ hB _ (slotsOf ⟨n, E⟩) (mem_slotsL n E) hb]
  simp only [Dset, mem_filter, List.mem_toFinset]
  exact ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩

end QECDecodingHardness.AllThree

end S_EncC

section S_CnotFam

open OAI.MetricKMedian.Binary

namespace QECDecodingHardness.AllThree
open PricingWithTips

noncomputable def tcnotDecoderTM :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) tcnotDecoder :=
  ((BooleanLists.packProgram.comp tcnotDecoder_poly.program).congr tcnotDecoder
    (fun _ => rfl)).stock

noncomputable def gwProgram : PolyProgram id id Gw :=
  ((BooleanLists.packProgram.comp Gw_poly.program).comp BooleanLists.unpackProgram).congr Gw
    (fun _ => rfl)

noncomputable def gCTM :
    Turing.TM2ComputableInPolyTime encodeThreeDMInstance
      (encodeDecodingInstance (f := .transversalCNOTZ)) gC :=
  (gwProgram.of_word (f := gC) (fun I => Gw_correct I)).stock

theorem tcnot_family :
    ∃ (g : ThreeDMInstance → DecodingInstance .transversalCNOTZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .transversalCNOTZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .transversalCNOTZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) :=
  ⟨gC, tcnotDecoder, ⟨gCTM⟩, ⟨tcnotDecoderTM⟩, fun I a h => gC_correct I a h⟩

end QECDecodingHardness.AllThree

end S_CnotFam

open QECDecodingHardness.AllThree PricingWithTips in
theorem solution :
    ∃ (g : ThreeDMInstance → DecodingInstance .transversalCNOTZ) (D : List Bool → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeThreeDMInstance
        (encodeDecodingInstance (f := .transversalCNOTZ)) g) ∧
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) D) ∧
      ∀ (I : ThreeDMInstance) (a : List Bool),
        MinimumAnswer (familySystem .transversalCNOTZ (g I).1) (g I).2 a →
          (D a = true ↔ ThreeDMYes I) :=
  QECDecodingHardness.AllThree.tcnot_family
