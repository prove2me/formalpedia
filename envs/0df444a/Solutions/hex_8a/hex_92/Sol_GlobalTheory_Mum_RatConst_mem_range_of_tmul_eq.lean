-- Prove2me | solution 1 for GlobalTheory.Mum.RatConst.mem_range_of_tmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T07:34:33.336351+00:00
-- url     : https://prove2.me/submissions/6a763636-6cd2-4398-81cc-3d5de949a1a4

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_33.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatingConstantMemTraitFractionField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.RatConst
open scoped TensorProduct
theorem _root_.solution {K F O : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup O] [Module K O]
    {t u : O} {c : F} (ht : t ≠ 0) (h : (1 : F) ⊗ₜ[K] t = c ⊗ₜ[K] u) : ∃ x : K, algebraMap K F x = c := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual K O, g t ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact ht ((Module.forall_dual_apply_eq_zero_iff K t).mp hcon)
  have key := congrArg (fun z => TensorProduct.rid K F (LinearMap.lTensor F g z)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at key
  rw [Algebra.smul_def, Algebra.smul_def, _root_.mul_one] at key
  have hu : g u ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at key
    exact hg ((map_eq_zero (algebraMap K F)).mp key)
  refine ⟨g t / g u, ?_⟩
  rw [map_div₀, key, mul_div_cancel_left₀ _ ((map_ne_zero (algebraMap K F)).mpr hu)]
