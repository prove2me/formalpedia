-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_strip_near
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:45:00.291467+00:00
-- url     : https://prove2.me/submissions/c91a00a0-8d8a-4110-a2f6-6cafa59da774

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_f7.hex_b7.Thm_Erdos910_Rudin_Plane_subset_arc
import Theorems.hex_db.hex_b2.Thm_Erdos910_Rudin_Plane_exists_strip_local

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

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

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

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {U Z : Section Q} (hZ : Z.IsStrip U) {x t : ℝ}
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (ht : t ∈ heights U)
    (hp : (stage U.k).φ (x, t) ∈ Z.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z₀ : Section Q, Z₀.IsStrip Z ∧ ∀ q ∈ Z₀.carrier, ∃ x'' ∈ Ioo (U.i : ℝ) (U.j + 1),
      ∃ t'' ∈ heights U, |t'' - t| < ε ∧ q = (stage U.k).φ (x'', t'') := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  set T := Ioo (t - ε) (t + ε) ∩ Ioo 0 1
  have hsub : Ioo (U.i : ℝ) (U.j + 1) ×ˢ T ⊆ orect (stage U.k).L := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩
  have hO := (stage U.k).emb.isOpen _ hsub (isOpen_Ioo.prod (isOpen_Ioo.inter isOpen_Ioo))
  have hpO : (stage U.k).φ (x, t) ∈ (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ T) :=
    ⟨(x, t), ⟨hx, ⟨by linarith, by linarith⟩, heights_subset_Ioo U ht⟩, rfl⟩
  obtain ⟨Z₀, hZ₀, hloc⟩ := exists_strip_local Z hp hO hpO
  refine ⟨Z₀, hZ₀, fun q hq => ?_⟩
  obtain ⟨C, hC, hqC, hCZ, w, hwC, hwO⟩ := hloc q hq
  have hqU := hZ.1 (hZ₀.1 hq)
  rw [carrier_eq] at hqU
  obtain ⟨⟨x'', t''⟩, ⟨hx'', ht''⟩, rfl⟩ := hqU
  have hCarc := subset_arc U hC ((hCZ.trans hZ₀.1).trans hZ.1) ht'' hqC
    (Ioo_subset_Icc_self hx'')
  obtain ⟨⟨x₄, t₄⟩, ⟨hx₄, ht₄⟩, he₄⟩ := hCarc hwC
  rw [mem_singleton_iff] at ht₄
  subst ht₄
  obtain ⟨⟨x₅, t₅⟩, ⟨hx₅, ht₅⟩, he₅⟩ := hwO
  have := hinj (hsub ⟨hx₅, ht₅⟩ |> orect_subset_rect _)
    (box_subset_rect U Ioo_subset_Icc_self (singleton_subset_iff.2 (heights_subset_Icc U ht''))
      (show (x₄, t₄) ∈ _ from ⟨hx₄, rfl⟩)) (he₅.trans he₄.symm)
  simp only [Prod.mk.injEq] at this
  refine ⟨x'', hx'', t₄, ht'', ?_, rfl⟩
  rw [← this.2, abs_lt]
  exact ⟨by linarith [ht₅.1.1], by linarith [ht₅.1.2]⟩
