-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_strip_forall_meets
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:43:42.78178+00:00
-- url     : https://prove2.me/submissions/3f3077a2-d978-4c3e-8eb5-389451e1fc0e

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_4f.hex_fc.Thm_Erdos910_Rudin_Chains_comp_Islice
import Theorems.hex_40.hex_1d.Thm_Erdos910_Rudin_Chains_exists_piece
import Theorems.hex_cd.hex_ce.Thm_Erdos910_Rudin_Chains_IsPiece_exists_hor_eq
import Theorems.hex_8e.hex_6a.Thm_Erdos910_Rudin_Plane_subset_of_isStrip
import Theorems.hex_cf.hex_d5.Thm_Erdos910_Rudin_Plane_pieceSection_point
import Theorems.hex_1b.hex_27.Thm_Erdos910_Rudin_Plane_pieceSection_isStrip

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

theorem heights_nonempty : (heights U).Nonempty := by
  obtain ⟨q, hqI, hql⟩ := Q.I_inter_link_nonempty U.k (i := U.i) (by
    show U.i < (stage U.k).L; have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  have hql' : q ∈ U.links := mem_iUnion₂.2 ⟨U.i, ⟨le_rfl, U.i_le_j⟩, hql⟩
  obtain ⟨⟨x, y⟩, hp, -⟩ := (I_inter_links U ▸ ⟨hqI, hql'⟩ :
    q ∈ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U))
  exact ⟨y, hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

end Piece

theorem IsPiece.abs_hgt_sub_le {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {y y' : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) : |pc.hgt y - pc.hgt y'| ≤ 1 / pc.P := by
  have hP := h.P_pos
  have : pc.hgt y - pc.hgt y' = pc.σ * (y - y') / pc.P := by simp only [hgt]; ring
  rw [this, abs_div, abs_mul, abs_of_pos hP]
  have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
  rw [hσ, one_mul]
  gcongr
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]

end Chains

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

theorem carrier_nonempty (U : Section Q) : U.carrier.Nonempty := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨y, hy⟩ := heights_nonempty U
  rw [carrier_eq]
  exact ⟨_, ⟨((U.i : ℝ) + 1 / 2, y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩⟩

theorem arc_subset_carrier (W : Section Q) {y : ℝ} (hy : y ∈ heights W) : arc W y ⊆ W.carrier := by
  rw [carrier_eq]; exact image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hy))

theorem isPreconnected_arc (W : Section Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    IsPreconnected (arc W y) :=
  (isPreconnected_Ioo.prod isPreconnected_singleton).image _
    ((stage W.k).emb.cont.mono (box_subset_rect W Ioo_subset_Icc_self (singleton_subset_iff.2 hy)))

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem pieceSection_i : ((pieceSection U h).i : ℝ) = pc.c := rfl

theorem pieceSection_j : ((pieceSection U h).j : ℝ) + 1 = pc.e := by
  have := h.run.1
  show (((pc.e - 1 : ℕ)) : ℝ) + 1 = pc.e
  rw [Nat.cast_sub (by omega)]; simp

end piece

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
theorem solution (V W : Section Q) (h : (V.carrier ∩ W.carrier).Nonempty) :
    ∃ X : Section Q, X.IsStrip V ∧
      ∀ X' : Section Q, X'.IsStrip X → (X'.carrier ∩ W.carrier).Nonempty := by
  obtain ⟨p, hpV, hpW⟩ := h
  have hpV' := hpV
  rw [carrier_eq] at hpV'
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩ := hpV'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hpW.2
  have hrect : (x₀, y₀) ∈ rect (stage V.k).L :=
    box_subset_rect V Ioo_subset_Icc_self (heights_subset_Icc V) ⟨hx₀, hy₀⟩
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 (stage V.k).emb.cont _ hrect r hr
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 6 : ℝ) < 1 by norm_num)
  have hI : (x₀, y₀) ∈ Islice (base planeHomeomorph) (V.k + 1) :=
    (mem_Islice_iff V (Ioo_subset_Icc_self hx₀)).2 hy₀
  rw [← comp_Islice _ (V.k + 1) d] at hI
  obtain ⟨p', hp'I, hp'e⟩ := hI
  have hp'r := Islice_subset_rect _ _ hp'I
  have hab := Section.runI V
  obtain ⟨pc, hpc, hp'c⟩ := exists_piece hab d p' hp'r (by
    rw [hp'e, cast_succ_prime]; exact Ioo_subset_Icc_self hx₀)
  have hpi := isPiece_of_mem hab d pc hpc
  have hform := hpi.formula p'.1 hp'c p'.2 hp'r.2
  rw [Prod.mk.eta, hp'e] at hform
  have hy₀' : y₀ = pc.hgt p'.2 := (Prod.mk.inj hform).2
  refine ⟨pieceSection V hpi, pieceSection_isStrip V hpi, fun X' hX' => ?_⟩
  set X := pieceSection V hpi
  obtain ⟨q, hq⟩ := carrier_nonempty X'
  have hqX := hX'.1 hq
  have hqX' := hqX
  rw [carrier_eq] at hqX'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hqe⟩ := hqX'
  have hy01 := heights_subset_Icc X hy
  have hC := subset_of_isStrip hX' (isPreconnected_arc X hy01) (arc_subset_carrier X hy)
    ⟨q, ⟨(x, y), ⟨hx, rfl⟩, hqe⟩, hq⟩
  obtain ⟨xs, hxs, hxse⟩ := hpi.exists_hor_eq (by rw [cast_succ_prime]; exact hx₀)
  have hxs' : xs ∈ Ioo (X.i : ℝ) (X.j + 1) := by
    rw [pieceSection_i, pieceSection_j]; exact hxs
  have hz : (stage X.k).φ (xs, y) ∈ X'.carrier := hC ⟨(xs, y), ⟨hxs', rfl⟩, rfl⟩
  refine ⟨_, hz, hz.1, ?_⟩
  obtain ⟨heq, -⟩ := pieceSection_point V hpi (Ioo_subset_Icc_self hxs) hy
  rw [heq, hxse]
  apply hball
  rw [mem_ball]
  apply hcont
  · have := comp_mapsTo _ (V.k + 1) d
      (hpi.box_subset_rect (show (xs, y) ∈ _ from ⟨Ioo_subset_Icc_self hxs, hy01⟩))
    rwa [hpi.formula _ (Ioo_subset_Icc_self hxs) _ hy01, hxse] at this
  · rw [Prod.dist_eq, dist_self, Real.dist_eq, hy₀']
    have h1 := hpi.abs_hgt_sub_le hy01 hp'r.2
    have h2 : 1 / pc.P ≤ (1 / 6 : ℝ) ^ d := by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpi.scale
    exact max_lt hδ (by linarith)
