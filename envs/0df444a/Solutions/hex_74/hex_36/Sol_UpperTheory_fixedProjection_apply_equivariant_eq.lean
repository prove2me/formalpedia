-- Prove2me | solution 1 for UpperTheory.fixedProjection_apply_equivariant_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:03:35.277748+00:00
-- url     : https://prove2.me/submissions/b372edb8-1b55-4d33-94c5-6e1290378c45

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_23.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionApplyEquivariantEq
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_ff.hex_24.Thm_GroundTheory_Automorphic_coinvariantsKer_le_ker_of_invariant
import Theorems.hex_30.hex_f2.Thm_GroundTheory_Automorphic_sub_fixedProj_mem
import Theorems.hex_3c.hex_0f.Thm_UpperTheory_ConvolutionTheory_C_Sf_isClosed_fixU
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf
namespace UpperTheory
theorem _root_.solution :
    ∀ (G H S : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [AddCommGroup S] [Module ℂ S] (τ : Representation ℂ G S) (hτ : GroundTheory.Automorphic.IsSmooth τ) (π : UnitaryRep G H) (U : Subgroup G) (hUc : IsCompact (U : Set G)) (hUo : IsOpen (U : Set G)) (f : S →ₗ[ℂ] H), Eqv τ π ⊤ f → ∀ x, prj (fixU π U) (f x) = f (fixedProj τ hτ hUc hUo x) := by
  intro G H S _ _ _ _ _ _ _ _ _ _ _ τ hτ π U hUc hUo f hf x
  have hc : (fixU π U).topologicalClosure = fixU π U := (isClosed_fixU π U).submodule_topologicalClosure_eq
  have hm : ∀ v, v ∈ (fixU π U).topologicalClosure ↔ v ∈ fixU π U := fun v => by rw [hc]
  have hy : f (fixedProj τ hτ hUc hUo x : S) ∈ fixU π U := fun u hu => by
    rw [← hf.map, (fixedProj τ hτ hUc hUo x).2 u hu]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hm _).2 hy) fun b hb => ?_
  have hb' : b ∈ fixU π U := (hm _).1 hb
  rw [← map_sub, ← inner_conj_symm, map_eq_zero_iff _ (starRingEnd ℂ).injective]
  let φ : S →ₗ[ℂ] ℂ := (innerSL ℂ b).toLinearMap ∘ₗ f
  have hφ : ∀ k ∈ U, ∀ v, φ (τ k v) = φ v := fun k hk v => by
    show inner ℂ b (f (τ k v)) = inner ℂ b (f v)
    rw [hf.map, ← ContinuousLinearMap.adjoint_inner_left, UnitaryRep.adjoint_map, hb' _ (U.inv_mem hk)]
  exact coinvariantsKer_le_ker_of_invariant hφ (sub_fixedProj_mem hτ hUc hUo x)
end UpperTheory
