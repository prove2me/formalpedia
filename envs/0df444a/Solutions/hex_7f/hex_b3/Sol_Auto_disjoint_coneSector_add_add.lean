-- Prove2me | solution 1 for Auto.disjoint_coneSector_add_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:38:21.44058+00:00
-- url     : https://prove2.me/submissions/51e70fb7-fade-47ad-b677-2563fabb23f5

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_c3.hex_9b.Thm_Auto_det3_conePt_pos
public import Theorems.hex_9b.hex_9a.Thm_Auto_forbidden_pairing_add_add

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}
namespace Auto
theorem _root_.solution (ha : 0 < a) (hh : 0 < h)
    (h12 : ∀ s ∈ I₁, ∀ t ∈ I₂, 2 * h ≤ t - s)
    (h23 : ∀ s ∈ I₂, ∀ t ∈ I₃, 2 * h ≤ t - s)
    (h34 : ∀ s ∈ I₃, ∀ t ∈ I₄, 2 * h ≤ t - s) :
    Disjoint (coneSector a h I₁ + coneSector a h I₂)
      (coneSector a h I₃ + coneSector a h I₄) := by
  rw [Set.disjoint_left]
  rintro ξ hleft hright
  obtain ⟨p, ⟨r₁, t₁, ε₁, hr₁, ht₁, he₁, rfl⟩, q, ⟨r₂, t₂, ε₂, hr₂, ht₂, he₂, rfl⟩, hpq⟩ :=
    Set.mem_add.mp hleft
  obtain ⟨u, ⟨r₃, t₃, ε₃, hr₃, ht₃, he₃, rfl⟩, v, ⟨r₄, t₄, ε₄, hr₄, ht₄, he₄, rfl⟩, huv⟩ :=
    Set.mem_add.mp hright
  have hg12 : 2 * h ≤ t₂ - t₁ := h12 t₁ ht₁ t₂ ht₂
  have hg23 : 2 * h ≤ t₃ - t₂ := h23 t₂ ht₂ t₃ ht₃
  have hg34 : 2 * h ≤ t₄ - t₃ := h34 t₃ ht₃ t₄ ht₄
  have hg13 : 2 * h ≤ t₃ - t₁ := by linarith
  have hrp₁ : 0 < r₁ := lt_of_lt_of_le ha hr₁
  have hrp₂ : 0 < r₂ := lt_of_lt_of_le ha hr₂
  have hrp₃ : 0 < r₃ := lt_of_lt_of_le ha hr₃
  have hrp₄ : 0 < r₄ := lt_of_lt_of_le ha hr₄
  have hd₁ : 0 < det3 (conePt r₁ t₁ ε₁) (conePt r₃ t₃ ε₃) (conePt r₄ t₄ ε₄) :=
    det3_conePt_pos hh hrp₁ hrp₃ hrp₄ hg13 hg34 he₁ he₃ he₄
  have hd₂ : 0 < det3 (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃) (conePt r₄ t₄ ε₄) :=
    det3_conePt_pos hh hrp₂ hrp₃ hrp₄ hg23 hg34 he₂ he₃ he₄
  exact forbidden_pairing_add_add hd₁ hd₂ (hpq.trans huv.symm)
end Auto
