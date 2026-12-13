-- Prove2me | solution 1 for Erdos910.Rudin.Plane.strip_heights
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:46:02.626352+00:00
-- url     : https://prove2.me/submissions/91343c8f-ba6f-42d4-a90e-75496bb30a3c

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_1e.hex_7e.Thm_Erdos910_Rudin_Plane_strip_arc
import Theorems.hex_a7.hex_5b.Thm_Erdos910_Rudin_Plane_strip_arc_of_end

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

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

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

theorem isClosed_end0 (W : Section Q) : IsClosed W.end0 := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end0_eq]
  exact ((isCompact_singleton.prod (isCompact_heights W)).image_of_continuousOn
    ((stage W.k).emb.cont.mono (box_subset_rect W (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
      (heights_subset_Icc W)))).isClosed

theorem isClosed_end1 (W : Section Q) : IsClosed W.end1 := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end1_eq]
  exact ((isCompact_singleton.prod (isCompact_heights W)).image_of_continuousOn
    ((stage W.k).emb.cont.mono (box_subset_rect W (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)
      (heights_subset_Icc W)))).isClosed

theorem strip_arc_of_mem {U V : Section Q} (hV : V.IsStrip U) {t x : ℝ} (ht : t ∈ heights U)
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hw : (stage U.k).φ (x, t) ∈ V.carrier) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end0 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end1) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end1 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end0)) :=
  strip_arc hV ht (by
    have hw' := hw
    rw [carrier_eq] at hw'
    obtain ⟨⟨x', s⟩, ⟨hx', hs⟩, he⟩ := hw'
    exact ⟨s, hs, x', Ioo_subset_Icc_self hx', he ▸ subset_closure ⟨(x, t), ⟨hx, mem_singleton _⟩, rfl⟩⟩)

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
theorem solution {U V : Section Q} (hV : V.IsStrip U) :
    ∃ K : Set ℝ, IsClosed K ∧ K ⊆ heights U ∧
      V.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ K) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have haI : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  have hcont : ContinuousOn (fun t => (stage U.k).φ ((U.i : ℝ), t)) (heights U) :=
    (stage U.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => box_subset_rect U (singleton_subset_iff.2 haI) (heights_subset_Icc U)
        (show ((U.i : ℝ), t) ∈ _ from ⟨rfl, ht⟩))
  refine ⟨{t | t ∈ heights U ∧ (stage U.k).φ ((U.i : ℝ), t) ∈ V.ends},
    hcont.preimage_isClosed_of_isClosed (isCompact_heights U).isClosed
      ((isClosed_end0 V).union (isClosed_end1 V)), fun t ht => ht.1, ?_⟩
  ext w
  constructor
  · intro hw
    have hwU := hV.1 hw
    rw [carrier_eq] at hwU
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hwU
    refine ⟨(x, t), ⟨hx, ht, ?_⟩, rfl⟩
    rcases (strip_arc_of_mem hV ht hx hw).2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨⟨x, t⟩, ⟨hx, ht, hE⟩, rfl⟩
    exact (strip_arc_of_end hV ht haI hE).1 ⟨(x, t), ⟨hx, mem_singleton _⟩, rfl⟩
