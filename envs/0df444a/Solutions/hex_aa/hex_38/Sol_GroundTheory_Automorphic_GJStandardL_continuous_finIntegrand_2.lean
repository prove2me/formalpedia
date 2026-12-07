-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.continuous_finIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:22:57.238483+00:00
-- url     : https://prove2.me/submissions/a4efacd4-f69b-42b0-8f5d-8065265d4c43

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_dd.hex_92.Thm_GroundTheory_Automorphic_GJStandardL_localIntegrand_eq_one
import Theorems.hex_41.hex_e4.Thm_P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_92.hex_9e.Thm_GroundTheory_Automorphic_Measures_isOpen_box
import Theorems.hex_20.hex_40.Thm_GroundTheory_Automorphic_RestrictedHaar_finprod_eq_prod_of_mem_box
import Theorems.hex_84.hex_93.Thm_GroundTheory_Automorphic_RestrictedHaar_isOpen_box
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n)
    (hsph : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (integralGL (v.adicCompletion K) n) ∧ ℓ v (ξ v) = 1)
    (hξ : ∀ v, ξ v ∈ smoothVectors (π v)) (s : ℂ) :
    Continuous (finIntegrand Φ π ξ ℓ s) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  set e := AdelicGLn.finiteRestrictedEquiv K n
  have hfin : {v : HeightOneSpectrum (𝓞 K) | e y v ∉ integralGL (v.adicCompletion K) n}.Finite :=
    Filter.eventually_cofinite.1 (e y).2
  set T := S ∪ hfin.toFinset with hT
  have hopen : IsOpen (e ⁻¹' (RestrictedHaar.box (fun v ↦ integralGL (v.adicCompletion K) n) T :
      Set (Πʳ v : HeightOneSpectrum (𝓞 K), [GL (Fin n) (v.adicCompletion K),
        (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))]))) :=
    (RestrictedHaar.isOpen_box _ (fun v ↦ isOpen_integralGL _ n) T).preimage e.continuous
  have hy : y ∈ e ⁻¹' (RestrictedHaar.box (fun v ↦ integralGL (v.adicCompletion K) n) T :
      Set (Πʳ v : HeightOneSpectrum (𝓞 K), [GL (Fin n) (v.adicCompletion K),
        (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))])) := by
    intro v hv
    by_contra h
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  have heq : ∀ z ∈ e ⁻¹' (RestrictedHaar.box (fun v ↦ integralGL (v.adicCompletion K) n) T :
      Set (Πʳ v : HeightOneSpectrum (𝓞 K), [GL (Fin n) (v.adicCompletion K),
        (integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K)))])),
      finIntegrand Φ π ξ ℓ s z = ∏ v ∈ T, localIntegrand Φ π ξ ℓ s v (e z v) := by
    intro z hz
    refine RestrictedHaar.finprod_eq_prod_of_mem_box
      (G := fun v : HeightOneSpectrum (𝓞 K) ↦ GL (Fin n) (v.adicCompletion K))
      (fun v ↦ integralGL (v.adicCompletion K) n) (F := fun v ↦ localIntegrand Φ π ξ ℓ s v)
      (fun v hv k hk ↦ ?_) hz
    exact localIntegrand_eq_one hS0 hsph s (fun h ↦ hv (Finset.mem_union_left _ h)) hk
  have hc : Continuous fun z : AdelicGLn.FiniteAdelicGL K n ↦ ∏ v ∈ T, localIntegrand Φ π ξ ℓ s v (e z v) :=
    continuous_finsetProd _ fun v _ ↦ (continuous_localIntegrand' hSB hS0 hξ s v).comp
      ((RestrictedProduct.continuous_eval v).comp e.continuous)
  refine hc.continuousAt.congr ?_
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact (heq z hz).symm
end GroundTheory.Automorphic.GJStandardL
