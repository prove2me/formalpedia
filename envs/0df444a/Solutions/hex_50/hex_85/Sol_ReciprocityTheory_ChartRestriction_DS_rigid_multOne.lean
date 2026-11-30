-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.rigid_multOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:11:07.025309+00:00
-- url     : https://prove2.me/submissions/ddab6c15-22bf-4692-b12e-a54bdd5acc31

import Definitions.hex_4b.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_RigidOrth
import Definitions.hex_f0.hex_e6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOneA
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Theorems.hex_48.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_generatedSub_closure_le
import Theorems.hex_03.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_rigid_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε : Fin n → Bool} {lam : Fin n → ℝ} (hgap : StdGap ε lam)
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D} (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v)
    (j' : V →ₗ[ℂ] H) (hj : ∀ k ∈ Kset ε, ∀ v w : V, ((w : D) : H) = σ k ((v : D) : H) → j' w = σ k (j' v))
    (hrange : ∀ v : V, j' v ∈ closGen E V)
    (horth : ∀ v v' : V, inner ℂ (j' v') ((v : D) : H) = 0) :
    j' = 0 := by
  ext v'
  have hort := rigid_orth hgap hσ hD hV hc hVK j' hj horth
  have hle : ((genSub E V).map D.subtype).topologicalClosure ≤
      (Submodule.span ℂ {j' v'})ᗮ := by
    apply generatedSub_closure_le hσ hD _ (Submodule.isClosed_orthogonal _)
    intro g hg v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hort g hg ⟨v, hv⟩ v'
  have hmem : j' v' ∈ (Submodule.span ℂ {j' v'})ᗮ := hle (hrange v')
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.mp hmem
end ReciprocityTheory.ChartRestriction.DS
