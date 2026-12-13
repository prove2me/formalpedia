-- Prove2me | solution 1 for Erdos910.Rudin.Plane.line_of_run
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.572486+00:00
-- url     : https://prove2.me/submissions/b3796332-8e3c-4e3e-a0d7-e044e7b04b6f

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_c7.hex_13.Thm_Erdos910_Rudin_Plane_eq_height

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
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

theorem pre_subset_Islice {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    p ∈ Islice (base planeHomeomorph) (t + 1) := by
  have h := hXI hp.2
  rw [I_eq t] at h
  obtain ⟨p', hp', he⟩ := h
  rwa [(stage t).emb.inj (Islice_subset_rect _ _ hp') hp.1 he] at hp'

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
theorem solution {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) :
    ∃ c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, p.1 ∈ Icc c e ∧ p.2 = y := by
  by_cases hne : (pre X t).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine ⟨c, e, p₀.2, fun x hx => ?_,
      fun p hp => ⟨hsub p hp, eq_height hXc hXp hXI hrun hsub hp hp₀⟩⟩
    exact Islice_indep _ (x := p₀.1) (y := p₀.2) (hrun _ (hsub p₀ hp₀) _ hx)
      (pre_subset_Islice hXI hp₀)
  · exact ⟨1, 0, 0, fun x hx => absurd (hx.1.trans hx.2) (by norm_num),
      fun p hp => absurd ⟨p, hp⟩ hne⟩
