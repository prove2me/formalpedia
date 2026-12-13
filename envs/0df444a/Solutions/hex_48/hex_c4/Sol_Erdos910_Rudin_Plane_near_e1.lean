-- Prove2me | solution 1 for Erdos910.Rudin.Plane.near_e1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:09.178082+00:00
-- url     : https://prove2.me/submissions/0669188c-8625-418d-bbcf-75c757b270aa

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_9d.hex_bc.Thm_Erdos910_Rudin_Plane_seg_side

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem I_inter_links :
    Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  rw [I_eq U.k, Section.links_eq, ← (stage U.k).emb.inj.image_inter (Islice_subset_rect _ _)
    (box_subset_rect U subset_rfl subset_rfl)]
  congr 1
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨h.2.1, (mem_Islice_iff U h.2.1).1 h.1⟩,
    fun h => ⟨(mem_Islice_iff U h.1).2 h.2, h.1, heights_subset_Icc U h.2⟩⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem mem_I_of_heights {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ Q.I := by
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := by
    rw [I_inter_links]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact this.1

/-- Continuity of the chart of `U`, in the form used below. -/
theorem cont_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ > 0, ∀ x' y', x' ∈ Icc (U.i : ℝ) (U.j + 1) → y' ∈ Icc (0 : ℝ) 1 →
      |x' - x| < δ → |y' - y| < δ →
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ (mem_rect_U U hx hy) ρ hρ
  refine ⟨δ, hδ, fun x' y' hx' hy' h1 h2 => h _ (mem_rect_U U hx' hy') ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

/-- An open window in the chart of `U`. -/
theorem isOpen_window {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) {O : Set ℝ}
    (hO : IsOpen O) : IsOpen ((stage U.k).φ '' (Ioo x₁ x₂ ×ˢ (O ∩ Ioo 0 1))) :=
  (stage U.k).emb.isOpen _ (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩)
    (isOpen_Ioo.prod (hO.inter isOpen_Ioo))

theorem L_ge_U : (U.j : ℝ) + 2 ≤ (stage U.k).L := (Section.bounds U).2.2

theorem win_rect {x₁ x₂ x y : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) (hx : x ∈ Ioo x₁ x₂)
    (hy : y ∈ Ioo (0 : ℝ) 1) : (x, y) ∈ rect (stage U.k).L :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy.1.le, hy.2.le⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.y_mem (h : β.Ok U) {y : ℝ} (hy : y ∈ β.C) : y ∈ Icc (0 : ℝ) 1 :=
  heights_subset_Icc U (h.2.2.2.1 hy)

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

/-- A neighbourhood of a point of a box in which `S` does not meet the box. -/
theorem exists_S_free (hSc : IsClosed S) (hβ : β.Ok U) {x y : ℝ} (hx : x ∈ Icc β.a β.b)
    (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) :
    ∃ δ > 0, ∀ x' ∈ Icc β.a β.b, ∀ y' ∈ heights U, |x' - x| < δ → |y' - y| < δ →
      (stage U.k).φ (x', y') ∉ S := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl _ hq
  obtain ⟨δ, hδ, h⟩ := cont_U U (hβ.a_mem hx) (hβ.y_mem hy) hρ
  exact ⟨δ, hδ, fun x' hx' y' hy' h1 h2 => hball (h x' y' (hβ.a_mem hx')
    (heights_subset_Icc U hy') h1 h2)⟩

/-- The value of a point near which the chart stays in an open set. -/
theorem exists_stay (hβ : β.Ok U) {x y : ℝ} (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) {O : Set E}
    (hO : IsOpen O) (hq : (stage U.k).φ (x, y) ∈ O) :
    ∃ δ > 0, ∀ y' ∈ Icc (0 : ℝ) 1, |y' - y| < δ → (stage U.k).φ (x, y') ∈ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hq
  obtain ⟨δ, hδ, h⟩ := cont_U U (hβ.a_mem hx) (hβ.y_mem hy) hρ
  exact ⟨δ, hδ, fun y' hy' h2 => hball (h x y' (hβ.a_mem hx) hy' (by simpa using hδ) h2)⟩

end sides

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}
theorem solution (hSc : IsClosed S) (hβ : β.Ok U) (hSe : Disjoint S (β.e0 U ∪ β.e1 U))
    (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) :
    ∃ η > 0, ∀ x ∈ Ioo (β.b - η) β.b, ∀ y' ∈ β.C, |y' - y| < η →
      (stage U.k).φ (x, y') ∈ B' := by
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  have hi1 := (Section.bounds U).1
  have hL := L_ge_U U
  have hz0 : (stage U.k).φ (β.b, y) ∉ S := fun h =>
    Set.disjoint_left.1 hSe h (Or.inr ⟨(β.b, y), ⟨mem_singleton _, hy⟩, rfl⟩)
  obtain ⟨δ₀, hδ₀, hfree⟩ := exists_S_free hSc hβ ⟨hab.le, le_rfl⟩ hy hz0
  set δ := min δ₀ ((β.b - β.a) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  have hδb : β.a < β.b - δ := by linarith [min_le_right δ₀ ((β.b - β.a) / 2)]
  have hsegS : ∀ y' ∈ β.C, |y' - y| < δ → ∀ x ∈ Ioo (β.b - δ) β.b,
      (stage U.k).φ (x, y') ∉ S :=
    fun y' hy' hyy x hx => hfree x ⟨by linarith [hx.1], hx.2.le⟩ y' (hC.1 hy')
      (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (lt_of_lt_of_le hyy hδ1)
  have hside : ∀ y' ∈ β.C, |y' - y| < δ →
      (∀ x ∈ Ioo (β.b - δ) β.b, (stage U.k).φ (x, y') ∈ A') ∨
        (∀ x ∈ Ioo (β.b - δ) β.b, (stage U.k).φ (x, y') ∈ B') :=
    fun y' hy' hyy => seg_side hβ hsp hy' hδb.le le_rfl (hsegS y' hy' hyy)
  set x₀ := β.b - δ / 2 with hx₀def
  have hx₀ : x₀ ∈ Ioo (β.b - δ) β.b := ⟨by linarith, by linarith⟩
  have hx₀I : x₀ ∈ Icc β.a β.b := ⟨by linarith, by linarith⟩
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, -, h1⟩ := hsp
  have hy01 := heights_subset_Ioo U (hC.1 hy)
  have hyB : (stage U.k).φ (x₀, y) ∈ B' := by
    rcases hside y hy (by simpa using hδ) with h | h
    swap
    · exact h x₀ hx₀
    exfalso
    have hxA := h x₀ hx₀
    rw [hA] at hxA
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOA hxA.2
    set η := min δ' (min δ (min y (1 - y)))
    have hη : 0 < η := lt_min hδ' (lt_min hδ (lt_min hy01.1 (by linarith [hy01.2])))
    have hη1 : η ≤ δ' := min_le_left _ _
    have hη2 : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    set N := (stage U.k).φ '' (Ioo x₀ (β.b + 1 / 2) ×ˢ (Ioo (y - η) (y + η) ∩ Ioo 0 1))
    have hN : IsOpen N := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
    have hzN : (stage U.k).φ (β.b, y) ∈ N :=
      ⟨(β.b, y), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hy01⟩, rfl⟩
    obtain ⟨w, hwN, hwB⟩ :=
      _root_.mem_closure_iff.1 (h1 ⟨(β.b, y), ⟨mem_singleton _, hy⟩, rfl⟩) N hN hzN
    have hwR : w ∈ β.reg U := by
      have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inr hwB
      exact this.1
    obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hwR
    obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwN
    have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
      (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hyy : |y₂ - y| < η := by rw [abs_lt]; constructor <;> linarith [hy₂.1, hy₂.2]
    have hA₂ : (stage U.k).φ (x₀, y₂) ∈ A' := by
      rw [hA]
      exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) (hC.1 hy₁),
        hstay y₂ (hβ.y_mem hy₁) (lt_of_lt_of_le hyy hη1)⟩
    rcases hside y₂ hy₁ (lt_of_lt_of_le hyy hη2) with h' | h'
    · exact Set.disjoint_left.1 hd (h' x₂ ⟨by linarith [hx₂.1], hx₁.2⟩) hwB
    · exact Set.disjoint_left.1 hd hA₂ (h' x₀ hx₀)
  have hyB' := hyB
  rw [hB] at hyB'
  obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOB hyB'.2
  refine ⟨min δ' (δ / 2), lt_min hδ' (by linarith), fun x hx y' hy' hyy => ?_⟩
  have hyy1 : |y' - y| < δ' := lt_of_lt_of_le hyy (min_le_left _ _)
  have hyy2 : |y' - y| < δ := by linarith [min_le_right δ' (δ / 2)]
  have hxx : x ∈ Ioo (β.b - δ) β.b := ⟨by linarith [hx.1, min_le_right δ' (δ / 2)], hx.2⟩
  have hB₀ : (stage U.k).φ (x₀, y') ∈ B' := by
    rw [hB]
    exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) (hC.1 hy'), hstay y' (hβ.y_mem hy') hyy1⟩
  rcases hside y' hy' hyy2 with h' | h'
  · exact absurd hB₀ (Set.disjoint_left.1 hd (h' x₀ hx₀))
  · exact h' x hxx
