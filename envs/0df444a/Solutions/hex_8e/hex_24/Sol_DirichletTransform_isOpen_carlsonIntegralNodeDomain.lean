-- Prove2me | solution 1 for DirichletTransform.isOpen_carlsonIntegralNodeDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:41:50.280412+00:00
-- url     : https://prove2.me/submissions/d150d77b-b3ab-4a63-9b38-e7d005e44786

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Theorems.hex_b4.hex_c5.Thm_DirichletTransform_mem_carlsonIntegralNodeDomain_iff
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_05.hex_c3.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_mono
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {D : Set ℂ} (hD : IsOpen D) :
    IsOpen (carlsonIntegralNodeDomain (ι := ι) D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : Continuous (fun p : (ι → ℂ) × (ι → ℝ) => carlsonAffineForm p.1 p.2) := by
    unfold carlsonAffineForm
    fun_prop
  have h := (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι).eventually_forall_of_forall_eventually
    (x₀ := z) (P := fun w u => carlsonAffineForm w u ∈ D)
    (fun u hu => (hD.preimage hc).eventually_mem
      (mem_carlsonIntegralNodeDomain_iff.mp hz u hu))
  exact h.mono fun _ hw => mem_carlsonIntegralNodeDomain_iff.mpr hw
end DirichletTransform
