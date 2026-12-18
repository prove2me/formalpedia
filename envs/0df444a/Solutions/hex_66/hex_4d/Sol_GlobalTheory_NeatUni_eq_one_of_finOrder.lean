-- Prove2me | solution 1 for GlobalTheory.NeatUni.eq_one_of_finOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T10:56:57.778772+00:00
-- url     : https://prove2.me/submissions/c41130d4-339f-4185-a4a1-775c787c77c0

import Mathlib
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClassTrivialStabiliserAtTypePlace
import Theorems.hex_10.hex_36.Thm_GlobalTheory_NeatUni_int_dvd_of_mem
import Theorems.hex_79.hex_b5.Thm_GlobalTheory_NeatUni_geom_sum_expand
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_90.hex_cc.Thm_Formalism_FourierDecayAlt_P_S6x2_pow_mem_pow
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_92.hex_8b.Thm_Formalism_NG_IdemLiftAlt_mul_mem_right
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_2b.hex_db.Thm_GlobalTheory_ExportSeries_SplitSet_mul_eq_zero
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_17.hex_fd.Thm_GlobalTheory_QuadraticZeta_int_dvd_of_mem
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NeatUni
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain
open Formalism.AUTREP (GAf)
open scoped TensorProduct
namespace GlobalTheory.NeatUni
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {P : Ideal R} (hP : P ≠ ⊤) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (h : (p : R) ∈ P) (h2 : (p : R) ∉ P ^ 2) {ζ : R} (hζ : IsOfFinOrder ζ) (h1 : ζ - 1 ∈ P) : ζ = 1 := by
  by_contra hne
  have ho : orderOf ζ ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  obtain ⟨l, hl, c, hc⟩ := Nat.exists_prime_and_dvd ho
  have hpos := hζ.orderOf_pos
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hη1 : ζ ^ c ≠ 1 := pow_ne_one_of_lt_orderOf hc0.ne' (by rw [hc]; have := hl.two_le; nlinarith)
  have hηl : (ζ ^ c) ^ l = 1 := by rw [← pow_mul, mul_comm, ← hc, pow_orderOf_eq_one]
  have hπ : ζ ^ c - 1 ∈ P := by
    obtain ⟨u, hu⟩ := sub_one_dvd_pow_sub_one ζ c
    rw [hu]; exact P.mul_mem_right _ h1
  set π := ζ ^ c - 1 with hπd
  have hs : ∑ i ∈ Finset.range l, (1 + π) ^ i = 0 := by
    have := geom_sum_mul (ζ ^ c) l
    rw [hηl, sub_self] at this
    rw [show 1 + π = ζ ^ c by rw [hπd]; ring]
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hη1)
  obtain ⟨t, -, -, ht⟩ := geom_sum_expand π l
  rw [hs] at ht
  have e : (l : R) = -(((∑ i ∈ Finset.range l, i : ℕ) : R) * π + π ^ 2 * t) := by linear_combination -ht
  have hlP : (l : R) ∈ P := by
    rw [e, pow_two, mul_assoc]
    exact P.neg_mem (P.add_mem (P.mul_mem_left _ hπ) (P.mul_mem_right _ hπ))
  have hpl : p = l := (Nat.prime_dvd_prime_iff_eq hp hl).1
    (by exact_mod_cast int_dvd_of_mem hP hp h (z := l) (by exact_mod_cast hlP))
  subst hpl
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two hp2
  have hsum : ∑ i ∈ Finset.range p, i = p * d := by
    have := Finset.sum_range_id_mul_two p
    have e2 : p - 1 = 2 * d := by omega
    rw [e2] at this
    nlinarith
  apply h2
  rw [e, hsum]
  refine (P ^ 2).neg_mem ((P ^ 2).add_mem ?_ ((P ^ 2).mul_mem_right _ (Ideal.pow_mem_pow hπ 2)))
  rw [pow_two, Nat.cast_mul]
  exact Ideal.mul_mem_mul (P.mul_mem_right _ h) hπ
end GlobalTheory.NeatUni
