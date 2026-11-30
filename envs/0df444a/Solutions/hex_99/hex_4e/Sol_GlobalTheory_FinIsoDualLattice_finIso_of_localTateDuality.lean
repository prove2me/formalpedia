-- Prove2me | solution 1 for GlobalTheory.FinIsoDualLattice.finIso_of_localTateDuality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:48:05.148944+00:00
-- url     : https://prove2.me/submissions/bac1ea3d-cca6-4602-a11c-416f66ca2b35

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientOfCompleteNakayama
import Definitions.hex_6b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeModuleAdicCompleteSeparated
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizerStatement
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFreeStatement
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFreeModuleCompactAdicDvrStatement
import Definitions.hex_a8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleEqAddUniformizerSmulAddCoboundaryStatement
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModUniformiserCocyclesFiniteClassesLocalStatement
import Definitions.hex_2b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDuality
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_T_cocycle_eq_add_uniformizer_smul_add_coboundary
import Theorems.hex_d8.hex_bb.Thm_GlobalTheory_T_compact_dvr_adic_complete_separated_uniformizer
import Theorems.hex_e2.hex_46.Thm_GlobalTheory_T_dualLat_finite_free_of_isLatticeIn
import Theorems.hex_e2.hex_ec.Thm_GlobalTheory_T_finite_free_module_compact_adic_dvr
import Theorems.hex_26.hex_f6.Thm_GlobalTheory_T_modUniformiser_cocycles_finite_classes_local
import Theorems.hex_e0.hex_e7.Thm_GlobalTheory_finite_quotient_of_complete_nakayama
import Theorems.hex_88.hex_59.Thm_GlobalTheory_freeModule_adicComplete_separated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal ReciprocityTheory.ChartRestriction.T2
open GlobalTheory GlobalTheory.FinIsoDualLattice
namespace GlobalTheory.FinIsoDualLattice
theorem _root_.solution (hT : Formalism.GaloisCohomology.LocalTateDualityK) : FinIso := by
  intro p _ K O _ _ _ _ _ _ _ VT VT' _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ hK hO i D hD
  obtain ⟨hR, hC, hT2, hA, hpm, hp0⟩ := hO
  haveI := hR; haveI := hC; haveI := hT2; haveI := hD.t2'
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨hFin, hFree⟩ := GlobalTheory.T.dualLat_finite_free_of_isLatticeIn D.bT D.T hD.lat hD.perf
  haveI := hFin; haveI := hFree
  obtain ⟨hcpl, hsep⟩ := GlobalTheory.T.compact_dvr_adic_complete_separated_uniformizer hA ϖ hϖ
  obtain ⟨hcT, hsT⟩ := GlobalTheory.freeModule_adicComplete_separated ϖ hcpl hsep (↥D.T')
  obtain ⟨hcomp, hopen, hemb⟩ := GlobalTheory.T.finite_free_module_compact_adic_dvr hA (M := ↥D.T') ϖ hϖ
  haveI := hcomp
  have hρ : ContAction D.ρTl' := sub_contAction D.contT' D.T' D.stT'
  have hpϖ : (p : O) ∈ Ideal.span {ϖ} := by
    rwa [← Irreducible.maximalIdeal_eq hϖ]
  obtain ⟨s, hs⟩ := GlobalTheory.T.modUniformiser_cocycles_finite_classes_local hT hK i D.ρTl' hρ ϖ hpϖ hopen
  have hl := GlobalTheory.T.cocycle_eq_add_uniformizer_smul_add_coboundary D.ρTl' hρ ϖ hemb.isEmbedding s hs
  have hd : ∀ t : ↥D.T', d0 D.ρTl' t ∈ Z1 D.ρTl' := fun t => by
    refine ⟨?_, fun g h => ?_⟩
    · exact (hρ.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    · simp only [amitsur_d0_apply, map_mul, Module.End.mul_apply, map_sub]; abel
  let d : ↥D.T' →ₗ[O] ↥(Z1 D.ρTl') := LinearMap.codRestrict _ (d0 D.ρTl') hd
  have hdN : LinearMap.range d ≤ (B1 D.ρTl').comap (Z1 D.ρTl').subtype := by
    rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩
  have hZ : ∀ c : ↥(Z1 D.ρTl'), (∀ n : ℕ, ∃ z : ↥(Z1 D.ρTl'), c = ϖ ^ n • z) → c = 0 := by
    intro c hc
    apply Subtype.ext; funext g
    exact hsT _ fun n => by
      obtain ⟨z, hz⟩ := hc n
      exact ⟨(z : G → ↥D.T') g, by rw [hz]; rfl⟩
  refine GlobalTheory.finite_quotient_of_complete_nakayama ϖ hcpl hcT hZ d _ hdN s fun c => ?_
  obtain ⟨a, c', x, hx⟩ := hl c
  refine ⟨a, c', x, Subtype.ext ?_⟩
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, d, LinearMap.codRestrict_apply]
  exact hx
end GlobalTheory.FinIsoDualLattice
