-- Prove2me | solution 1 for GlobalTheory.HeisLineTheta.norm_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:22:33.791746+00:00
-- url     : https://prove2.me/submissions/ed762a5c-6ba6-49fb-9b04-845f8ab87dbb

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Theorems.hex_39.hex_0b.Thm_GlobalTheory_HeisLineTheta_embFin_natCast_mul
import Theorems.hex_54.hex_99.Thm_GlobalTheory_HeisLineTheta_embFin_add_neg
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral
import Theorems.hex_be.hex_32.Thm_GlobalTheory_IntegralFinAdele_natCast_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ad.hex_51.Thm_P2M_GlobalTheory_IntegralFinAdele_mul_apply__0be81b228c3f
import Theorems.hex_7c.hex_7f.Thm_P2M_GlobalTheory_OrbitGrowth_mul_apply__1ef562d11778
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.HeisLineTheta
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeisLineTheta
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hc : Continuous ψ) (y : FiniteAdeleRing (𝓞 F) F) :
    ‖ψ (embFin y)‖ = 1 := by
  set K := {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ HeightOneSpectrum.adicCompletionIntegers F v} with hKdef
  have hK : IsCompact K := GlobalTheory.AdeleCocompact.isCompact_integral F
  have hφ : Continuous fun a : FiniteAdeleRing (𝓞 F) F => ψ (embFin a) :=
    hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  have hmul : ∀ (n : ℕ) (a : FiniteAdeleRing (𝓞 F) F),
      ψ (embFin ((n : FiniteAdeleRing (𝓞 F) F) * a)) = ψ (embFin a) ^ n := by
    intro n a
    rw [embFin_natCast_mul, AddChar.map_nsmul_eq_pow]
  have hKn : ∀ a ∈ K, ∀ n : ℕ, (n : FiniteAdeleRing (𝓞 F) F) * a ∈ K := fun a ha n v => by
    rw [GlobalTheory.IntegralFinAdele.mul_apply', GlobalTheory.IntegralFinAdele.natCast_apply]
    exact mul_mem (HeightOneSpectrum.coe_mem_adicCompletionIntegers v _) (ha v)
  have hle : ∀ a ∈ K, ‖ψ (embFin a)‖ ≤ 1 := by
    intro a ha
    by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    have := hM _ (hKn a ha n)
    rw [hmul, norm_pow] at this
    linarith
  have hneg : ∀ a ∈ K, -a ∈ K := fun a ha v => by
    have : (-a) v = -(a v) := rfl
    rw [this]
    exact neg_mem (ha v)
  have h1 : ∀ a ∈ K, ‖ψ (embFin a)‖ = 1 := by
    intro a ha
    have e : ψ (embFin a) * ψ (embFin (-a)) = 1 := by
      rw [← AddChar.map_add_eq_mul, embFin_add_neg, AddChar.map_zero_eq_one]
    have e2 := congrArg norm e
    rw [norm_mul, norm_one] at e2
    have := hle a ha
    have := hle (-a) (hneg a ha)
    nlinarith [norm_nonneg (ψ (embFin a)), norm_nonneg (ψ (embFin (-a)))]
  obtain ⟨N, hN, hNa⟩ := GlobalTheory.IntegralFinAdele.exists_nat_mul_integral F y
  have := h1 _ hNa
  rw [hmul, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
end GlobalTheory.HeisLineTheta
