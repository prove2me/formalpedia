-- Prove2me | solution 1 for Erdos910.Rudin.Plane.cover_of_line
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:42:40.4886+00:00
-- url     : https://prove2.me/submissions/cdc6da4f-8a17-4271-abee-96752822b43b

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_4e.hex_49.Thm_Erdos910_Rudin_exists_countable_cover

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

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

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
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

theorem I_subset_image (t : ℕ) : Q.I ⊆ (stage t).φ '' rect (stage t).L := by
  rw [I_eq t]
  exact image_mono (Islice_subset_rect _ _)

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
theorem solution {X : Set E} (hXI : X ⊆ Q.I) (W : Section Q) {t : ℕ} {c e y : ℝ}
    (hline : ∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1))
    (hpt : ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by
  set g : ℝ → E := fun x => (stage t).φ (x, y) with hg
  have hgc : ContinuousOn g (Icc c e) :=
    (stage t).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => Islice_subset_rect _ _ (hline x hx)
  have hgI : g '' Icc c e ⊆ Q.I := by
    rintro _ ⟨x, hx, rfl⟩
    rw [I_eq t]
    exact mem_image_of_mem _ (hline x hx)
  obtain ⟨T, hTc, hTW, hT⟩ := exists_countable_cover hgc hgI (isOpen_interior (s := W.links))
  refine ⟨T, hTc, hTW, ?_⟩
  rintro z ⟨hzX, hzW⟩
  obtain ⟨p, hp, rfl⟩ := I_subset_image t (hXI hzX)
  obtain ⟨hpx, hpy⟩ := hpt p ⟨hp, hzX⟩ hzW
  have hgp : g p.1 = (stage t).φ p := by
    simp only [hg]
    rw [← hpy]
  obtain ⟨w, hwT, hw⟩ := hT p.1 hpx (by rw [hgp]; exact hzW.2)
  rw [hgp] at hw
  exact mem_iUnion₂.2 ⟨w, hwT, hw⟩
