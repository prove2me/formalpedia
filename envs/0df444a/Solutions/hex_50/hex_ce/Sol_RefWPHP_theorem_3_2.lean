-- Prove2me | solution 1 for RefWPHP.theorem_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:25:19.193204+00:00
-- url     : https://prove2.me/submissions/b59524ec-b936-4f70-ba06-011b1678c941
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF
import Theorems.hex_f7.hex_d7.Thm_RefWPHP_lemma_3_1
import Theorems.hex_3f.hex_31.Thm_RefWPHP_eq_3_39

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Size
open PKFormula RefWPHP.Dev.Basic

theorem size_or {V : Type} (l : List (PKFormula V)) : size (or l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

def csize {V : Type} (Γ : Cedent V) : ℕ := (Γ.map size).sum

theorem derivSize_cons {V : Type} (Γ : Cedent V) (ρ : List (Cedent V)) :
    derivSize (Γ :: ρ) = 1 + csize Γ + derivSize ρ := by
  simp [derivSize, csize]

end RefWPHP.Dev.Size
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Form
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

variable {V W : Type}

end RefWPHP.Dev.Form
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Gadget
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form

variable {V : Type}

theorem isPK_depth_mono {Φ : Set (Cedent V)} {d d' : ℕ} {ρ : List (Cedent V)}
    (h : IsPKDerivation d Φ ρ) (hd : d ≤ d') : IsPKDerivation d' Φ ρ :=
  fun i hi => ⟨(h i hi).1, fun φ hφ => ((h i hi).2 φ hφ).trans hd⟩

end RefWPHP.Dev.Gadget
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.SigmaSize
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

theorem size_or_pos {L W : ℕ} (ps : List (Fin L)) (b : Fin W) :
    size (or (ps.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) = ps.length + 1 := by
  rw [size_or]; simp [size, Function.comp_def]

theorem layerSlots_length (π : LayeredRef φ L D) (k : Fin D) : (layerSlots π k).length ≤ L := by
  simp only [layerSlots]
  exact (List.length_filter_le _ _).trans (by simp)

theorem size_E (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) : size (E π W k b) ≤ L + 1 := by
  unfold E; rw [size_or_pos]; have := layerSlots_length π k; simpa using Nat.succ_le_succ this

theorem size_sub_pos {L W : ℕ} (l : List (Fin L)) (len : ℕ) (h : l.length ≤ len) (b : Fin W) :
    size (or (l.map fun C => (pos (C, b) : PKFormula (Fin L × Fin W)))) ≤ len + 1 := by
  rw [size_or_pos]; omega

theorem size_Rsub (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (i : Fin n) :
    size (Rsub π W k b i) ≤ L + 1 := by
  unfold Rsub
  exact size_sub_pos _ L ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem size_Wsub (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (A : Fin m) :
    size (Wsub π W k b A) ≤ L + 1 := by
  unfold Wsub
  exact size_sub_pos _ L ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem size_Lsub (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) (ℓ : Lit n) :
    size (Lsub π W k b ℓ) ≤ L + 1 := by
  unfold Lsub
  exact size_sub_pos _ L ((List.length_filter_le _ _).trans (layerSlots_length π k)) b

theorem size_Rall (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b : Fin W) :
    size (Rall π W k b) ≤ n * (L + 1) + 1 := by
  unfold Rall
  rw [size_or]
  have hel : ∀ x ∈ ((List.finRange n).map fun i => Rsub π W k b i).map size, x ≤ L + 1 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, ⟨i, _, rfl⟩, rfl⟩ := hx
    exact size_Rsub π W k b i
  have := List.sum_le_card_nsmul _ (L + 1) hel
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at this
  omega

theorem size_filterMap_T {L W : ℕ} (g : Fin L → Option (Fin L)) (slots : List (Fin L))
    (hs : slots.length ≤ L) (b c : Fin W) :
    size (or (slots.filterMap fun C => (g C).map fun l => Tpair C l b c)) ≤ 4 * L + 1 := by
  rw [size_or]
  have hlen : (slots.filterMap fun C => (g C).map fun l => Tpair C l b c).length ≤ L :=
    (List.length_filterMap_le _ _).trans hs
  have hel : ∀ x ∈ (slots.filterMap fun C => (g C).map fun l => Tpair C l b c).map size, x ≤ 4 := by
    intro x hx
    simp only [List.mem_map, List.mem_filterMap] at hx
    obtain ⟨y, ⟨a, _, h⟩, rfl⟩ := hx
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, _, rfl⟩ := h
    simp [Tpair, size]
  have := List.sum_le_card_nsmul _ 4 hel
  simp only [List.length_map, smul_eq_mul] at this
  nlinarith

theorem size_Pleft (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    size (Pleft π W k b c) ≤ 4 * L + 1 :=
  size_filterMap_T (fun C => (π.step k C).left?) _ (layerSlots_length π k) b c

theorem size_Pright (π : LayeredRef φ L D) (W : ℕ) (k : Fin D) (b c : Fin W) :
    size (Pright π W k b c) ≤ 4 * L + 1 :=
  size_filterMap_T (fun C => (π.step k C).right?) _ (layerSlots_length π k) b c

theorem size_atBlock {X : Type} (f : X → ℕ) (b : ℕ) (D W s : ℕ) (B : Fin (s + 1)) (root : X)
    (grid : Fin D → Fin W → X) (other : X) (h1 : f root ≤ b) (h2 : ∀ k c, f (grid k c) ≤ b)
    (h3 : f other ≤ b) : f (atBlock D W s B root grid other) ≤ b := by
  unfold atBlock
  split_ifs with h
  · exact h1
  · cases hg : gridOf D W B.val with
    | none => exact h3
    | some p => exact h2 p.1 p.2

theorem size_sigma (π : LayeredRef φ L D) (s : ℕ) (x : RefVar n m s) :
    size (sigma π s x) ≤ (n + 4) * (L + 1) := by
  have hnl : ∀ a : ℕ, a ≤ L + 1 → a ≤ (n + 4) * (L + 1) := fun a h => by nlinarith
  have hn1 : n * (L + 1) + 1 ≤ (n + 4) * (L + 1) := by nlinarith
  have h4 : 4 * L + 1 ≤ (n + 4) * (L + 1) := by nlinarith
  have h1 : 1 ≤ (n + 4) * (L + 1) := by nlinarith
  have hbot : size (bot : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
    simp [bot, size]; exact h1
  have htop : size (top : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
    simp [top, size]; exact h1
  cases x with
  | enable B =>
    exact size_atBlock size _ _ _ _ B _ _ _ htop (fun k b => hnl _ (size_E π _ k b)) hbot
  | derived B =>
    exact size_atBlock size _ _ _ _ B _ _ _ htop (fun k b => (size_Rall π _ k b).trans hn1) hbot
  | weak B A =>
    exact size_atBlock size _ _ _ _ B _ _ _ hbot (fun k b => hnl _ (size_Wsub π _ k b A)) hbot
  | lit B ℓ =>
    exact size_atBlock size _ _ _ _ B _ _ _ hbot (fun k b => hnl _ (size_Lsub π _ k b ℓ)) hbot
  | res B i =>
    refine size_atBlock size _ _ _ _ B _ _ _ ?_ (fun k b => hnl _ (size_Rsub π _ k b i)) hbot
    split_ifs
    · exact htop
    · exact hbot
  | lpoint B B' =>
    have hp : ∀ (c : Fin (s / D)), size (pos (π.rootLeft, c) : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
      intro c; simp [size]; exact h1
    refine size_atBlock size _ _ _ _ B _ _ _ ?_ ?_ hbot
    · refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hp c
      · exact hbot
    · intro k b
      refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact h4.trans' (size_Pleft π _ k b c) |> fun t => by exact (size_Pleft π _ k b c).trans h4
      · exact hbot
  | rpoint B B' =>
    have hp : ∀ (c : Fin (s / D)), size (pos (π.rootRight, c) : PKFormula (Fin L × Fin (s / D))) ≤ (n + 4) * (L + 1) := by
      intro c; simp [size]; exact h1
    refine size_atBlock size _ _ _ _ B _ _ _ ?_ ?_ hbot
    · refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact hp c
      · exact hbot
    · intro k b
      refine size_atBlock size _ _ _ _ B' _ _ _ hbot (fun k' c => ?_) hbot
      split_ifs
      · exact (size_Pright π _ k b c).trans h4
      · exact hbot

end

end RefWPHP.Dev.SigmaSize
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.T32
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Gadget RefWPHP.Dev.SigmaSize

theorem derivSize_ge_length {V : Type} (R : List (Cedent V)) : R.length ≤ derivSize R := by
  induction R with
  | nil => simp [derivSize]
  | cons a t ih =>
    rw [derivSize_cons]; simp only [List.length_cons]; omega

theorem theorem_3_2 : ∃ c : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (d s T : ℕ), D ≤ s → s < L →
    (∃ ρ : List (Cedent (RefVar n m s)), IsPKRefutation d (refCNF φ s) ρ ∧ derivSize ρ ≤ T) →
    ∃ ρ' : List (Cedent (Fin L × Fin (s / D))),
      IsPKRefutation (d + 2) (phpCNF L (s / D)) ρ' ∧
      derivSize ρ' ≤ T * (L + D + s + n + m + 2) ^ c := by
  obtain ⟨c₁, h31⟩ := RefWPHP.lemma_3_1
  obtain ⟨c₂, h339⟩ := RefWPHP.eq_3_39
  refine ⟨c₁ + 4 * c₂ + 1, ?_⟩
  intro n m φ L D π d s T hDs hsL ⟨R, hRref, hT⟩
  obtain ⟨hdepth, ρ, hρ, hmem, hP⟩ := h31 φ π s hDs hsL
  obtain ⟨ρ', hρ', hsz⟩ := h339 (refCNF φ s) (phpCNF L (s / D)) (sigma π s) d
    ((n + 4) * (L + 1)) T ((L + D + s + n + m + 2) ^ c₁) hdepth (size_sigma π s) ⟨R, hRref, hT⟩
    ⟨ρ, isPK_depth_mono hρ (by omega), hmem, hP⟩
  refine ⟨ρ', hρ', ?_⟩
  set N := L + D + s + n + m + 2 with hN
  have hN2 : 2 ≤ N := by omega
  have hT1 : 1 ≤ T := by
    have hne : 0 < R.length := by
      rcases Nat.eq_zero_or_pos R.length with h | h
      · have := hRref.2; rw [List.length_eq_zero_iff] at h; subst h; simp at this
      · exact h
    have := derivSize_ge_length R; omega
  have hS : (n + 4) * (L + 1) + 2 ≤ N ^ 4 := by
    have h1 : n + 4 ≤ 2 * N := by omega
    have h2 : L + 1 ≤ N := by omega
    have h3 : (n + 4) * (L + 1) ≤ 2 * N * N := Nat.mul_le_mul h1 h2
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    have h5 : N ^ 4 = N ^ 2 * N ^ 2 := by ring
    nlinarith
  have hpow : ((n + 4) * (L + 1) + 2) ^ c₂ ≤ N ^ (4 * c₂) := by
    calc ((n + 4) * (L + 1) + 2) ^ c₂ ≤ (N ^ 4) ^ c₂ := Nat.pow_le_pow_left hS c₂
      _ = N ^ (4 * c₂) := by rw [← pow_mul]
  have e1 : N ^ c₁ ≤ T * N ^ (c₁ + 4 * c₂) := by
    calc N ^ c₁ ≤ N ^ (c₁ + 4 * c₂) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 1 * N ^ (c₁ + 4 * c₂) := by ring
      _ ≤ T * N ^ (c₁ + 4 * c₂) := Nat.mul_le_mul_right _ hT1
  have e2 : T * ((n + 4) * (L + 1) + 2) ^ c₂ ≤ T * N ^ (c₁ + 4 * c₂) := by
    refine Nat.mul_le_mul_left _ (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have e3 : T * N ^ (c₁ + 4 * c₂) + T * N ^ (c₁ + 4 * c₂) ≤ T * N ^ (c₁ + 4 * c₂ + 1) := by
    have : 2 * N ^ (c₁ + 4 * c₂) ≤ N ^ (c₁ + 4 * c₂ + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ hN2 |> fun h => by nlinarith [Nat.zero_le (N ^ (c₁ + 4 * c₂))]
    nlinarith
  omega

end RefWPHP.Dev.T32
end

section
namespace RefWPHP

theorem chk_theorem_3_2 : ∃ c : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)) {L D : ℕ}
    (π : LayeredRef φ L D) (d s T : ℕ), D ≤ s → s < L →
    (∃ ρ : List (Cedent (RefVar n m s)), IsPKRefutation d (refCNF φ s) ρ ∧ derivSize ρ ≤ T) →
    ∃ ρ' : List (Cedent (Fin L × Fin (s / D))),
      IsPKRefutation (d + 2) (phpCNF L (s / D)) ρ' ∧
      derivSize ρ' ≤ T * (L + D + s + n + m + 2) ^ c := RefWPHP.Dev.T32.theorem_3_2

end RefWPHP
end

theorem solution : type_of% @RefWPHP.chk_theorem_3_2 := @RefWPHP.chk_theorem_3_2
