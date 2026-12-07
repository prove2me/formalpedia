-- Prove2me | solution 2 for GlobalTheory.TraceIncl.HidaSetting.theta_mem_typeP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:04.072478+00:00
-- url     : https://prove2.me/submissions/173b3598-285e-458c-9586-59ec638ac5d1

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_TraceIncl_mem_range_srcForm
import Theorems.hex_5a.hex_36.Thm_GlobalTheory_TraceIncl_sign_at_base_place_eq_embedding
import Theorems.hex_f7.hex_dc.Thm_GlobalTheory_TraceIncl_adForm_smul
import Theorems.hex_c9.hex_69.Thm_GlobalTheory_TraceIncl_HidaSetting_eq_of_adForm
import Theorems.hex_c9.hex_cc.Thm_GlobalTheory_TraceIncl_HidaSetting_clSum_equiv
import Theorems.hex_bb.hex_89.Thm_GlobalTheory_TraceIncl_HidaSetting_adForm_theta
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
open GlobalTheory.TraceIncl.HidaSetting
variable (h : HidaSetting R i t)
include h
namespace GlobalTheory.TraceIncl.HidaSetting
theorem _root_.solution {θ} (hθ : OnTies.IsClassSum R i t U ψ ph θ) (y : Fin (srcDim A i t U ψ) → D.what₂.LL) :
    θ y ∈ (R.FW i).typeP U ψ := by
  rcases subsingleton_or_nontrivial (Fin (R.nW i) → D.what₂.LL) with hs | hs
  · exact Subsingleton.elim 0 (θ y) ▸ Submodule.zero_mem _
  intro u
  refine h.eq_of_adForm fun v => ?_
  have e1 : adForm R i ((R.FW i).ρ u (θ y)) (fun ρ => v ρ) = sg0 D A ((R.FW i).chi u : D.what₂.LLˣ) •
      actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG u) (adForm R i (θ y) fun ρ => v ρ) :=
    DFunLike.congr_fun ((h.unif i _).2.2 u (θ y)) _
  have e2 := congrFun (h.clSum_equiv u (srcForm A i t U ψ y)) v
  rw [(mem_range_srcForm i t U ψ _).1 ⟨y, rfl⟩ u, map_smulₛₗ] at e2
  rw [e1, adForm_smul, MultilinearMap.smul_apply, h.adForm_theta hθ, map_smul, Units.val_mul, map_mul, mul_smul,
    smul_comm _ ph, smul_comm _ ph, smul_comm _ ph]
  exact congrArg₂ (fun (s : D.what₂.LL →+* ℂ) F => ph • s _ • F) (sign_at_base_place_eq_embedding R) e2.symm
end GlobalTheory.TraceIncl.HidaSetting
