-- Prove2me | solution 1 for SingularityLab.Geometry.glue_exists
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:23:39.727407+00:00
-- url     : https://prove2.me/submissions/f6d01819-a663-4a6f-989f-a26b8518e190

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}

/-- **Gluing of local solutions.**  `Q f t` is a germ property of `f` at `t` ("`f` solves the
equation at `t`"), `init f t` a germ functional (initial data).  If on a neighbourhood interval of
every point of `I` there are solutions with arbitrary data at any of its points, and solutions on
connected subintervals are determined by their data at one point, then there are global solutions on
the connected open `I` with arbitrary data. -/
private theorem __p2m_sourceProof_b20303a5ff8f9ea1 {I : Set ℝ} (hIc : IsPreconnected I) (Q : (ℝ → α) → ℝ → Prop)
    (init : (ℝ → α) → ℝ → β) (hQ : ∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[𝓝 t] g → Q f t → Q g t)
    (hinit : ∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[𝓝 t] g → init f t = init g t)
    (hex : ∀ t ∈ I, ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b, ∃ f, (∀ r ∈ K, Q f r) ∧ init f s = b)
    (huniq : ∀ {K : Set ℝ} {f g : ℝ → α}, IsOpen K → IsPreconnected K → K ⊆ I →
      (∀ r ∈ K, Q f r) → (∀ r ∈ K, Q g r) → ∀ s ∈ K, init f s = init g s → EqOn f g K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (b : β) : ∃ f, (∀ r ∈ I, Q f r) ∧ init f t₀ = b := by
  classical
  -- good parameters: reachable from `t₀` by one solution on a connected open subinterval
  set u : Set ℝ := {t | ∃ K f, IsOpen K ∧ IsPreconnected K ∧ t₀ ∈ K ∧ t ∈ K ∧ K ⊆ I ∧
    (∀ r ∈ K, Q f r) ∧ init f t₀ = b}
  have hu : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨K, f, hKo, hKc, h0K, htK, hKI, hQf, hif⟩
    exact Filter.mem_of_superset (hKo.mem_nhds htK) fun r hr =>
      ⟨K, f, hKo, hKc, h0K, hr, hKI, hQf, hif⟩
  have h0u : t₀ ∈ u := by
    obtain ⟨K, hKo, hKc, htK, hKI, hsol⟩ := hex t₀ ht₀
    obtain ⟨f, hQf, hif⟩ := hsol t₀ htK b
    exact ⟨K, f, hKo, hKc, htK, htK, hKI, hQf, hif⟩
  have hclosed : closure u ∩ I ⊆ u := by
    rintro t ⟨htc, htI⟩
    obtain ⟨L, hLo, hLc, htL, hLI, hsolL⟩ := hex t htI
    obtain ⟨t', ht'L, ht'u⟩ := mem_closure_iff_nhds.1 htc L (hLo.mem_nhds htL)
    obtain ⟨K, f, hKo, hKc, h0K, ht'K, hKI, hQf, hif⟩ := ht'u
    obtain ⟨g, hQg, hig⟩ := hsolL t' ht'L (init f t')
    have hfg : EqOn f g (K ∩ L) :=
      huniq (hKo.inter hLo) (isPreconnected_inter_real hKc hLc)
        (inter_subset_left.trans hKI) (fun r hr => hQf r hr.1) (fun r hr => hQg r hr.2) t'
        ⟨ht'K, ht'L⟩ hig.symm
    set h : ℝ → α := fun r => if r ∈ K then f r else g r
    have hhf : EqOn h f K := fun r hr => by simp [h, hr]
    have hhg : EqOn h g L := fun r hr => by
      by_cases hrK : r ∈ K
      · simp only [h, hrK, if_true]; exact hfg ⟨hrK, hr⟩
      · simp [h, hrK]
    refine ⟨K ∪ L, h, hKo.union hLo, IsPreconnected.union t' ht'K ht'L hKc hLc,
      Or.inl h0K, Or.inr htL, union_subset hKI hLI, fun r hr => ?_, ?_⟩
    · rcases hr with hr | hr
      · exact hQ (Filter.mem_of_superset (hKo.mem_nhds hr) fun r' hr' => (hhf hr').symm)
          (hQf r hr)
      · exact hQ (Filter.mem_of_superset (hLo.mem_nhds hr) fun r' hr' => (hhg hr').symm)
          (hQg r hr)
    · rw [hinit (Filter.mem_of_superset (hKo.mem_nhds h0K) fun r' hr' => hhf hr')]
      exact hif
  have hIu : I ⊆ u := hIc.subset_of_closure_inter_subset hu ⟨t₀, ht₀, h0u⟩
    (by rw [inter_comm]; exact fun t ⟨h1, h2⟩ => hclosed ⟨h2, h1⟩)
  -- one global solution
  have hu' : ∀ t, ∃ K f, t ∈ I → (IsOpen K ∧ IsPreconnected K ∧ t₀ ∈ K ∧ t ∈ K ∧ K ⊆ I ∧
      (∀ r ∈ K, Q f r) ∧ init f t₀ = b) := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨K, f, hK⟩ := hIu ht; exact ⟨K, f, fun _ => hK⟩
    · obtain ⟨K, f, -⟩ := h0u; exact ⟨K, f, fun h => absurd h ht⟩
  choose Kf fF hKf using hu'
  refine ⟨fun r => fF r r, fun t ht => ?_, ?_⟩
  · obtain ⟨hKo, hKc, h0K, htK, hKI, hQf, hif⟩ := hKf t ht
    have heq : EqOn (fun r => fF r r) (fF t) (Kf t) := fun r hr => by
      obtain ⟨hKo', hKc', h0K', hrK', hKI', hQf', hif'⟩ := hKf r (hKI hr)
      exact huniq (hKo'.inter hKo) (isPreconnected_inter_real hKc' hKc)
        (inter_subset_left.trans hKI') (fun r' hr' => hQf' r' hr'.1)
        (fun r' hr' => hQf r' hr'.2) t₀ ⟨h0K', h0K⟩ (hif'.trans hif.symm) ⟨hrK', hr⟩
    exact hQ (Filter.mem_of_superset (hKo.mem_nhds htK) fun r hr => (heq hr).symm) (hQf t htK)
  · obtain ⟨hKo, hKc, h0K, htK, hKI, hQf, hif⟩ := hKf t₀ ht₀
    have heq : EqOn (fun r => fF r r) (fF t₀) (Kf t₀) := fun r hr => by
      obtain ⟨hKo', hKc', h0K', hrK', hKI', hQf', hif'⟩ := hKf r (hKI hr)
      exact huniq (hKo'.inter hKo) (isPreconnected_inter_real hKc' hKc)
        (inter_subset_left.trans hKI') (fun r' hr' => hQf' r' hr'.1)
        (fun r' hr' => hQf r' hr'.2) t₀ ⟨h0K', h0K⟩ (hif'.trans hif.symm) ⟨hrK', hr⟩
    rw [hinit (Filter.mem_of_superset (hKo.mem_nhds htK) fun r hr => heq hr)]
    exact hif

end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)
























































end LorentzSpacetime

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.__p2m_sourceProof_b20303a5ff8f9ea1) := @SingularityLab.Geometry.__p2m_sourceProof_b20303a5ff8f9ea1
