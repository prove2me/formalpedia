-- Prove2me | solution 1 for Erdos910.Rudin.Plane.I_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:29:55.542506+00:00
-- url     : https://prove2.me/submissions/7f021b8f-c126-42bc-a352-ae044b3a82e5

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

namespace Chain

variable (Γ : Chain E)

variable {Γ}

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem star_antitone : Antitone fun n => (Q.Γ n).star :=
  antitone_nat_of_succ_le fun n => (Q.nested n).trans interior_subset

end RudinSeq

end Erdos910.Rudin
end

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

theorem star_eq (n : ℕ) : (Q.Γ n).star = (stage n).φ '' rect (stage n).L :=
  star_toChain (stage n).emb (by have := (stage n).lt; omega)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (k : ℕ) : Q.I = (stage k).φ '' Islice (base planeHomeomorph) (k + 1) := by
  rw [image_Islice]
  have h : ∀ d, (stages (base planeHomeomorph) (k + 1 + d)).φ ''
      rect (stages (base planeHomeomorph) (k + 1 + d)).L = (Q.Γ (k + d)).star := by
    intro d
    rw [star_eq, show k + 1 + d = k + d + 1 by omega]
  simp only [h]
  apply Subset.antisymm
  · exact subset_iInter fun d => iInter_subset _ (k + d)
  · intro x hx
    exact mem_iInter.2 fun n => Q.star_antitone (Nat.le_add_left n k) (mem_iInter.1 hx n)
