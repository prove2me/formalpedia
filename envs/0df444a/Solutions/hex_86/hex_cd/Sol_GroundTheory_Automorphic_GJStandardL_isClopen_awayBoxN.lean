-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.isClopen_awayBoxN
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:16.443045+00:00
-- url     : https://prove2.me/submissions/69d4b520-d8d3-4fd9-91b3-b1512815e033

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Theorems.hex_13.hex_f2.Thm_GroundTheory_Automorphic_GodementSection_isOpen_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClopen (awayBoxN (n := n) (K := K) S) := by
  have hA : IsClopen (GodementSection.awayIntegral S : Set (FiniteAdeleRing (𝓞 K) K)) :=
    ⟨AddSubgroup.isClosed_of_isOpen _ (GodementSection.isOpen_awayIntegral S),
      GodementSection.isOpen_awayIntegral S⟩
  have h : awayBoxN (n := n) (K := K) S =
      ⋂ ij : Fin n × Fin n, (fun y : Fin n × Fin n → FiniteAdeleRing (𝓞 K) K ↦ y ij) ⁻¹'
        (GodementSection.awayIntegral S : Set (FiniteAdeleRing (𝓞 K) K)) := by
    ext y
    simp only [awayBoxN, mem_iInter, mem_preimage, SetLike.mem_coe, GodementSection.mem_awayIntegral]
    rfl
  rw [h]
  exact isClopen_iInter_of_finite fun ij ↦ hA.preimage (continuous_apply ij)
