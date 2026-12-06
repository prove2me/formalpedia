-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.setupAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:36:10.330634+00:00
-- url     : https://prove2.me/submissions/c30195a9-1958-44a6-916c-3e13d27bfc20

import Definitions.hex_c9.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupExOf
import Definitions.hex_52.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupAlgPf
import Theorems.hex_9f.hex_30.Thm_PositivityTheory_Rg_BcB_F_SetupAlgPf_coe_pow_clm
import Theorems.hex_24.hex_03.Thm_PositivityTheory_Rg_BcB_F_SetupAlgPf_commU_lem
import Theorems.hex_2b.hex_c5.Thm_PositivityTheory_Rg_BcB_F_SetupAlgPf_comm_lem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open SetupAlgPf
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution : SetupAlg := by
  intro E _ _ _ n π S T K W X
  let _ := X.ft; let _ := X.ne; let _ := X.ng; let _ := X.ip; let _ := X.cs
  have hg0 : X.gen X.a₀ ∈ StarAlgebra.adjoin ℂ (Set.range X.gen) := StarAlgebra.subset_adjoin ℂ _ ⟨X.a₀, rfl⟩
  refine ⟨{
      A := Alg X.gen
      cr := algCR X.gen X.comm X.commStar
      sr := (inferInstance : StarRing (Alg X.gen))
      al := (inferInstance : Algebra ℂ (Alg X.gen))
      sm := (inferInstance : StarModule ℂ (Alg X.gen))
      ι := X.ι
      H := X.H
      R := Rb X.gen
      β := X.β
      m := X.m
      V := EuclideanSpace ℂ (Fin X.d)
      ρ := ρU X.gen
      u := (X.u : EuclideanSpace ℂ (Fin X.d) →ₗ[ℂ] EuclideanSpace ℂ (Fin X.d))
      p := pU X.gen X.v_ne X.eigv
      a₀ := ⟨X.gen X.a₀, hg0⟩
      pa₀ := ?_
      comm := comm_lem X.gen X.β X.βcomm
      commU := commU_lem X.gen X.u X.ucomm
      bound := ?_
      eig := ⟨X.v, X.v_ne, X.uv, fun g => hpv X.gen X.v_ne X.eigv g⟩
      read := ?_ }⟩
  · obtain ⟨c, hc, h⟩ := X.a₀v
    show pFun X.v (X.gen X.a₀) ≠ 0
    rw [pFun_eq X.v_ne h]
    exact hc
  · intro g hg
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hg
    obtain ⟨C, N, j, h⟩ := X.bound g.1 g.2 ⟨b.1, b.2, by rw [← hb]; rfl⟩
    refine ⟨C, N, j, h.mono fun k hk => ?_⟩
    have e : ((X.u : EuclideanSpace ℂ (Fin X.d) →ₗ[ℂ] EuclideanSpace ℂ (Fin X.d)) * ρU X.gen g) ^ k =
        (((X.u * (g : Prod' X.H X.d).2) ^ k : EuclideanSpace ℂ (Fin X.d) →L[ℂ] EuclideanSpace ℂ (Fin X.d)) :
          EuclideanSpace ℂ (Fin X.d) →ₗ[ℂ] EuclideanSpace ℂ (Fin X.d)) := by
      rw [coe_pow_clm, ContinuousLinearMap.toLinearMap_mul]
      rfl
    rw [e]
    exact hk
  · intro s χ hb hp h3
    exact X.read s χ hb (fun a _ => ⟨pU X.gen X.v_ne X.eigv a, hpv X.gen X.v_ne X.eigv a, hp a⟩) h3
end PositivityTheory.Rg.BcB.F
