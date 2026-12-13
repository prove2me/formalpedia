-- Prove2me | solution 1 for Erdos910.Rudin.Plane.cross_or_arc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:47:20.224967+00:00
-- url     : https://prove2.me/submissions/be77e69b-ea27-4bd5-a239-4443593274cc

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_27.hex_b7.Thm_Erdos910_Rudin_exit_point
import Theorems.hex_e9.hex_85.Thm_Erdos910_Rudin_Plane_cross_of_seg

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

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

section exit

variable {X : Type} [TopologicalSpace X]

end exit

section sep

variable {X : Type} [TopologicalSpace X]

end sep

namespace Plane

open Chains
open RudinSeq (Section)

theorem Cross.symm {Y U : Section Q} {P P' : Set E} (h : Cross Y U P P') : Cross Y U P' P := by
  obtain ⟨t, ht, x₁, x₂, h1, h12, h2, hc, hs⟩ := h
  exact ⟨t, ht, x₁, x₂, h1, h12, h2, hc.symm, hs⟩

theorem cont_seg (Y : Section Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Set ℝ}
    (hs : s ⊆ Icc (Y.i : ℝ) (Y.j + 1)) : ContinuousOn (fun x => (stage Y.k).φ (x, t)) s :=
  (stage Y.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => mem_rect_U Y (hs hx) ht)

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
theorem solution {S D F OD OF : Set E} (hSc : IsClosed S) (hOD : IsOpen OD)
    (hD : D = Q.I ∩ OD) (hOF : IsOpen OF) (hF : F = Q.I ∩ OF) (hDF : Disjoint D F)
    (hcov : Q.I \ S ⊆ D ∪ F)
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty →
      (D ∩ R.carrier).Nonempty ∧ (F ∩ R.carrier).Nonempty)
    {U : Section Q} (hUS : S ∩ closure U.carrier ⊆ U.carrier) (Y : Section Q) {t xs : ℝ}
    (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hsU : (stage Y.k).φ (xs, t) ∈ U.carrier) :
    Cross Y U D F ∨ ∀ x ∈ Ioo (Y.i : ℝ) (Y.j + 1), (stage Y.k).φ (x, t) ∈ S := by
  by_cases hall : ∀ x ∈ Ioo (Y.i : ℝ) (Y.j + 1), (stage Y.k).φ (x, t) ∈ S
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨x₁, hx₁, hx₁S⟩ := hall
  have hsub : uIcc xs x₁ ⊆ Ioo (Y.i : ℝ) (Y.j + 1) := ordConnected_Ioo.uIcc_subset hxs hx₁
  have hsubI : uIcc xs x₁ ⊆ Icc (Y.i : ℝ) (Y.j + 1) := hsub.trans Ioo_subset_Icc_self
  obtain ⟨p, hp, hpU, hpS, hseg⟩ := exit_point (g := fun x => (stage Y.k).φ (x, t))
    (cont_seg Y (heights_subset_Icc Y ht) hsubI) (U := U.carrier) (O := interior U.links)
    isOpen_interior
    (fun x hx => ⟨fun h => h.2, fun h => ⟨mem_I_of_heights Y (hsubI hx) ht, h⟩⟩) hSc
    (fun x _ h1 h2 => hUS ⟨h2, h1⟩) hsU hs (fun h => hx₁S h.2)
  have hpY := hsub hp
  have hseg' : ∀ x ∈ uIcc xs p, (stage Y.k).φ (x, t) ∈ U.carrier := hseg
  rcases hcov ⟨hpU.1, hpS⟩ with hpD | hpF
  · exact cross_of_seg hOD hD hDF (fun R hR => (hsplit R hR).2) U Y ht hxs hpY hs hpD hseg'
  · exact (cross_of_seg hOF hF hDF.symm (fun R hR => (hsplit R hR).1) U Y ht hxs hpY hs hpF
      hseg').symm
