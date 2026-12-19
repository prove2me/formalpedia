-- Prove2me | solution 1 for UpperTheory.V.Cj.H.wigSm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:08:17.592636+00:00
-- url     : https://prove2.me/submissions/b60dc938-6b89-4a52-8a65-773ab84342ea

import Definitions.hex_fe.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_CasimirResolventProjection
import Definitions.hex_8d.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_WigSub
import Definitions.hex_cd.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_ROpApply
import Definitions.hex_f0.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_SmSepDer
import Definitions.hex_bf.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_LocalLimitConjugates_TmulMem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_53.hex_a9.Thm_UpperTheory_V_Cj_H_capSm
import Theorems.hex_26.hex_7b.Thm_UpperTheory_V_Cj_H_smAB
import Theorems.hex_0c.hex_08.Thm_UpperTheory_V_Cj_H_wigSub
import Theorems.hex_be.hex_9f.Thm_UpperTheory_V_Lit_Bor_mem_tens
import Theorems.hex_2c.hex_71.Thm_UpperTheory_V_Lit_Bor_smA_apply
import Theorems.hex_76.hex_16.Thm_UpperTheory_V_Lit_Bor_smB_apply
import Theorems.hex_7e.hex_c3.Thm_UpperTheory_V_Lit_Bor_sum_cmp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
private theorem tens_map {W : Type} [AddCommGroup W] [Module ℂ W] {d : ℕ} (N : Submodule ℂ W)
    (T : Module.End ℂ (W ⊗[ℂ] (Fin d → ℂ))) (h : ∀ φ ∈ N, ∀ v, T (φ ⊗ₜ[ℂ] v) ∈ tens d N) :
    ∀ m ∈ tens d N, T m ∈ tens d N := by
  intro m hm
  rw [← sum_cmp m, map_sum]
  exact Submodule.sum_mem _ fun i _ => h _ (mem_tens.1 hm i) _
private theorem tmul_mem {W : Type} [AddCommGroup W] [Module ℂ W] {d : ℕ} {N : Submodule ℂ W} {φ : W} (h : φ ∈ N)
    (v : Fin d → ℂ) : φ ⊗ₜ[ℂ] v ∈ tens d N :=
  mem_tens.2 fun i => by rw [cmp_tmul]; exact N.smul_mem _ h
end

set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.UnitaryBC UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor UpperTheory.V.Lit.Dr
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory.V.Cj UpperTheory.V.Cj.H
namespace UpperTheory.V.Cj.H
theorem _root_.solution :
    UpperTheory.V.Cj.H.WigSm := by
  intro E _ _ _ a Ξ N hN τ m hm u q ω hc hd hv
  obtain ⟨hA, hB, hAB, -, -, hI⟩ := smAB E a Ξ
  obtain ⟨c1, c2, -, -⟩ := capSm E a Ξ τ u
  have hs : smA Ξ + smB Ξ = smLie Ξ := LinearMap.ext fun X => by
    rw [LinearMap.add_apply, smA_apply, smB_apply]; rfl
  have key := wigSub E a _ (smA Ξ) (smB Ξ) hA hB hAB (tens Ξ.d N)
    (fun X => tens_map N _ fun φ hφ v => by
      rw [smA_apply, LinearMap.rTensor_tmul]; exact tmul_mem (hN X φ hφ) _)
    (fun X => tens_map N _ fun φ hφ v => by
      rw [smB_apply, LinearMap.lTensor_tmul]; exact tmul_mem hφ _)
    τ (u + ((a : ℂ) - 1) / 2)
    ((cap τ u - (m.map (u + ·)).prod • (1 : Module.End ℂ (Sm E a))).rTensor (Fin Ξ.d → ℂ)) (by
      rw [c1, c2 m hm, LinearMap.rTensor_sub, LinearMap.rTensor_smul]
      congr 2
      exact LinearMap.rTensor_id _ _)
  rw [hs] at key
  cases q with
  | zero =>
    show app _ ω = 0
    refine AlternatingMap.ext fun Y => ?_
    exact key.1 ω (hI _ ω hc) hd Y
  | succ q =>
    obtain ⟨η, h1, h2⟩ := key.2 q ω (hI _ ω hc) hd (fun Y => mem_tens.2 (hv Y))
    exact ⟨η, fun X => mem_tens.1 (h1 X), AlternatingMap.ext fun Y => h2 Y⟩
end UpperTheory.V.Cj.H
