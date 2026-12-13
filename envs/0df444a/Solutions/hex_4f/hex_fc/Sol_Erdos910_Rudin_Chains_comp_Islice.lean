-- Prove2me | solution 1 for Erdos910.Rudin.Chains.comp_Islice
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:56.100864+00:00
-- url     : https://prove2.me/submissions/4566ab3b-2cab-4ecb-8ad3-2b7ed20e6a90

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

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

theorem approx_succ (s d : ℕ) : approx S₀ s (d + 1) = stepOf S₀ s '' approx S₀ (s + 1) d := rfl

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem image_approx (s d : ℕ) :
    (stages S₀ s).φ '' approx S₀ s d = (stages S₀ (s + d)).φ '' rect (stages S₀ (s + d)).L := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [approx_succ, ← image_comp, ← phi_succ, ih, show s + 1 + d = s + (d + 1) by omega]

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem image_Islice (s : ℕ) :
    (stages S₀ s).φ '' Islice S₀ s = ⋂ d, (stages S₀ (s + d)).φ '' rect (stages S₀ (s + d)).L := by
  rw [Islice, InjOn.image_iInter_eq ((stages S₀ s).emb.inj.mono
    (iUnion_subset fun d => approx_subset_rect S₀ s d))]
  exact iInter_congr fun d => image_approx S₀ s d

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

theorem image_rect_antitone :
    Antitone fun n => (stages S₀ n).φ '' rect (stages S₀ n).L := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [phi_succ, image_comp]
  exact image_mono ((stepOf_mapsTo S₀ n).image_subset.trans (orect_subset_rect _))

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

end Piece

end Chains

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
theorem solution (s d : ℕ) : comp S₀ s d '' Islice S₀ (s + d) = Islice S₀ s := by
  have hinj := (stages S₀ s).emb.inj
  rw [← hinj.image_eq_image_iff
    ((image_mono (Islice_subset_rect _ _)).trans (comp_mapsTo S₀ s d).image_subset)
    (Islice_subset_rect _ _), ← image_comp, ← phi_comp, image_Islice, image_Islice]
  apply Subset.antisymm
  · intro x hx
    refine mem_iInter.2 fun d' => image_rect_antitone S₀ (by omega : s + d' ≤ s + d + d') ?_
    exact mem_iInter.1 hx d'
  · intro x hx
    exact mem_iInter.2 fun d' => by
      rw [show s + d + d' = s + (d + d') by omega]; exact mem_iInter.1 hx (d + d')
