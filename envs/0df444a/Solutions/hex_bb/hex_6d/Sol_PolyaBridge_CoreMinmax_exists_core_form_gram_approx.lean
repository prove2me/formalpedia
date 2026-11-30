-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.exists_core_form_gram_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:21.10977+00:00
-- url     : https://prove2.me/submissions/6be6e04e-b6c4-4cd6-b95e-28560627214f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_23.hex_39.Thm_PolyaBridge_CoreMinmax_dense_core_families

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (S : Submodule ℝ V) (hS : Dense (S : Set V))
    {n : ℕ} (u : Fin n → V) (hu : LinearIndependent ℝ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin n → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℝ v ∧
      (∀ i l, |B (v i) (v l) - B (u i) (u l)| < ε) ∧
      (∀ i l, |⟪J (v i), J (v l)⟫_ℝ - ⟪J (u i), J (u l)⟫_ℝ| < ε) := by
  classical
  have hEnergy : ∀ᶠ v : Fin n → V in 𝓝 u,
      ∀ i l, |B (v i) (v l) - B (u i) (u l)| < ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro l
    have hc : Continuous (fun v : Fin n → V =>
        |B (v i) (v l) - B (u i) (u l)|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hMass : ∀ᶠ v : Fin n → V in 𝓝 u,
      ∀ i l, |⟪J (v i), J (v l)⟫_ℝ - ⟪J (u i), J (u l)⟫_ℝ| < ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro l
    have hc : Continuous (fun v : Fin n → V =>
        |⟪J (v i), J (v l)⟫_ℝ - ⟪J (u i), J (u l)⟫_ℝ|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨v, hvS, hv⟩ := (dense_core_families S hS n).inter_nhds_nonempty
    (hu.eventually.and (hEnergy.and hMass))
  exact ⟨v, (fun i => hvS i (Set.mem_univ i)), hv.1, hv.2.1, hv.2.2⟩
end PolyaBridge.CoreMinmax
