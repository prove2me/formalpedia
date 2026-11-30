-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.finSlice_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:32:55.810257+00:00
-- url     : https://prove2.me/submissions/6b254a44-f108-406d-aec8-9dac8fef38b3

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Theorems.hex_e9.hex_0b.Thm_GroundTheory_Automorphic_Adele2_comp_vecMul_mem_finiteSchwartzBruhat2
import Theorems.hex_ae.hex_cc.Thm_GroundTheory_Automorphic_Adele2_mem_finiteSchwartzBruhat2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {Φ : (Fin 2 → FiniteAdeleRing (𝓞 K) K) → ℂ}
    (hΦ : Φ ∈ finiteSchwartzBruhat2 K) (g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) :
    (fun b : FiniteAdeleRing (𝓞 K) K ↦
      Φ (![0, b] ᵥ* (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)))) ∈
        finiteSchwartzBruhat K := by
  obtain ⟨hlc, hcs⟩ := (mem_finiteSchwartzBruhat2 K).mp (comp_vecMul_mem_finiteSchwartzBruhat2 g hΦ)
  have hcl : Topology.IsClosedEmbedding (fun v : FiniteAdeleRing (𝓞 K) K ↦ ![0, v]) :=
    Function.LeftInverse.isClosedEmbedding (f := fun x : Fin 2 → FiniteAdeleRing (𝓞 K) K ↦ x 1)
      (fun v ↦ rfl) (continuous_apply 1)
      (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩))
  exact ⟨hlc.comp_continuous hcl.continuous, hcs.comp_isClosedEmbedding hcl⟩
end GroundTheory.Automorphic.GodementSection
