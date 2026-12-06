-- Prove2me | solution 1 for GlobalTheory.WeilSchrodingerSkew.latQ_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:39.807342+00:00
-- url     : https://prove2.me/submissions/443c3502-91fd-4588-b77b-5562233aa257

import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_WeilSchrodingerSkew_psi_mem_iff
import Theorems.hex_53.hex_0f.Thm_GlobalTheory_WeilSchrodingerSkew_psi_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
theorem solution {M N : Matrix (Fin k) (Fin k) D.host.E} (hMN : M * N = 1) (hNM : N * M = 1)
    (L' : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) (hL' : L'.IsLattice D.host.E) :
    (latQ D N L').IsLattice D.host.E := by
  classical
  have hback : ∀ x : Fin k → D.host.E, M *ᵥ star (star (N *ᵥ x)) = x := fun x => by
    rw [star_star, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hL'.fg
    refine ⟨s.image (fun a => M *ᵥ star a), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro y hy
      rw [Finset.coe_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact (psi_mem_iff D hNM a).2 (hs ▸ Submodule.subset_span ha)
    · intro x hx
      have hx' : star (N *ᵥ x) ∈ Submodule.span (𝓞 D.host.E) (s : Set (Fin k → D.host.E)) := hs.symm ▸ hx
      have key : ∀ a ∈ Submodule.span (𝓞 D.host.E) (s : Set (Fin k → D.host.E)),
          M *ᵥ star a ∈ Submodule.span (𝓞 D.host.E)
            ((s.image (fun a => M *ᵥ star a) : Finset (Fin k → D.host.E)) : Set (Fin k → D.host.E)) := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem a ha =>
          apply Submodule.subset_span
          rw [Finset.coe_image]
          exact ⟨a, ha, rfl⟩
        | zero => simp
        | add a b _ _ iha ihb =>
          rw [star_add, Matrix.mulVec_add]
          exact Submodule.add_mem _ iha ihb
        | smul c a _ ih =>
          rw [← algebraMap_smul D.host.E c a, psi_smul]
          have e : star (algebraMap (𝓞 D.host.E) D.host.E c) = algebraMap (𝓞 D.host.E) D.host.E (conjO D c) := rfl
          rw [e, algebraMap_smul]
          exact Submodule.smul_mem _ _ ih
      have := key _ hx'
      rwa [hback] at this
  · rw [eq_top_iff]
    intro x _
    have hx' : star (N *ᵥ x) ∈ Submodule.span D.host.E (L' : Set (Fin k → D.host.E)) := by
      rw [hL'.span_eq_top]; trivial
    have key : ∀ a ∈ Submodule.span D.host.E (L' : Set (Fin k → D.host.E)),
        M *ᵥ star a ∈ Submodule.span D.host.E ((latQ D N L' : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) :
          Set (Fin k → D.host.E)) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha => exact Submodule.subset_span ((psi_mem_iff D hNM a).2 ha)
      | zero => simp
      | add a b _ _ iha ihb =>
        rw [star_add, Matrix.mulVec_add]
        exact Submodule.add_mem _ iha ihb
      | smul c a _ ih =>
        rw [psi_smul]
        exact Submodule.smul_mem _ _ ih
    have := key _ hx'
    rwa [hback] at this
