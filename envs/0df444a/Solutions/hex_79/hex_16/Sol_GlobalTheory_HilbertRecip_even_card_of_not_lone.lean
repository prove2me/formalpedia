-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.even_card_of_not_lone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:16.177314+00:00
-- url     : https://prove2.me/submissions/80a5ea90-795b-4114-a311-7f968a7f5ff2

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
import Definitions.hex_1f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModLocalSquares
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_02.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberField
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitValuationEqOfAdm
import Definitions.hex_24.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissibleSupersetFinitePlaces
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_9f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQuadraticSqrtExtensionOfNotSquare
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsQuadraticSqrtExtensionBasicFacts
import Definitions.hex_35.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupUnitsLocalNormsSqrtNeTop
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_d7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAuxiliaryPlacesSquarePatternsSUnits
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupLocalSquaresEqTop
import Definitions.hex_a6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfSUnitLocalSquareFiniteRealPlaces
import Definitions.hex_18.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemGlobalNormOfMemLocalNorms
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_30.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IndexUnitsLocalSquaresFiniteRealPlacesLe
import Definitions.hex_92.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenCardOfNotLone
import Theorems.hex_bf.hex_f1.Thm_GlobalTheory_HilbertRecip_hs_eq_one_iff
import Theorems.hex_b8.hex_06.Thm_GlobalTheory_HilbertRecip_hs_eq_neg_one_iff
import Theorems.hex_7e.hex_e5.Thm_GlobalTheory_HilbertRecip_sqr_le_nrm
import Theorems.hex_15.hex_78.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_sqr
import Theorems.hex_25.hex_71.Thm_GlobalTheory_HilbertRecip_mem_sqr_of_isSquare
import Theorems.hex_96.hex_69.Thm_GlobalTheory_HilbertRecip_mem_locNorm_iff
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_bb.hex_8e.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_not_over
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_HilbertRecip_exists_single
import Theorems.hex_36.hex_8e.Thm_GlobalTheory_HilbertRecip_exists_index_le_two
import Theorems.hex_c2.hex_00.Thm_GlobalTheory_HilbertRecip_hs_prod
import Theorems.hex_c4.hex_5b.Thm_GlobalTheory_HilbertRecip_even_of_prod_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_67.hex_25.Thm_GlobalTheory_QNorm_exists_admissible_superset_finite_places
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_QNorm_exists_superset_mem_sUnits
import Theorems.hex_49.hex_20.Thm_GlobalTheory_QNorm_sUnits_sup_locNorm_ne_top
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
open GlobalTheory GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertRecip
theorem _root_.solution {a b : Fˣ} (L : Finset (Place F)) (hL : ∀ p, p ∈ L ↔ a ∉ nrm p b)
    (hl : ∀ p ∈ L, ¬ Lone p) : Even L.card := by
  classical
  by_cases hsq : IsSquare (b : F)
  · have hL0 : L = ∅ := Finset.eq_empty_of_forall_notMem fun p hp =>
      (hL p).1 hp (mem_nrm_of_sqr (mem_sqr_of_isSquare p hsq) a)
    simp [hL0]
  obtain ⟨S₁, -, hS₁⟩ := exists_superset_mem_sUnits F {a, b} ∅
  obtain ⟨S₂, hS₁₂, hS₂⟩ := exists_admissible_superset_finite_places F S₁
  obtain ⟨S, hS₂S, hidx⟩ := exists_index_le_two hsq hS₂ (hS₁ S₂ hS₁₂ b (by simp))
  have hS : admitted F S := hS₂.mono hS₂S
  have ha : a ∈ sUnits F S := hS₁ S (hS₁₂.trans hS₂S) a (by simp)
  have hb : b ∈ sUnits F S := hS₁ S (hS₁₂.trans hS₂S) b (by simp)
  have hH : (sUnits F S ⊔ locNorm F (b : F) S).index = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hidx with h | h
    · exact absurd (Subgroup.index_eq_one.1 h) (sUnits_sup_locNorm_ne_top F b S hS hb hsq)
    · exact h
  have hover : ∀ p ∈ L, Over S p := by
    intro p hp
    by_contra hno
    exact (hL p).1 hp (mem_nrm_of_not_over hS ha hb hno)
  have hns : ∀ p ∈ L, b ∉ sqr p := fun p hp hb' => (hL p).1 hp (mem_nrm_of_sqr hb' a)
  have hc : ∀ p ∈ L, ∃ x : Fˣ, x ∉ nrm p b ∧ ∀ q, Over S q → q ≠ p → x ∈ sqr q :=
    fun p hp => exists_single S (hover p hp) (hns p hp)
  choose! c hc1 hc2 using hc
  have hcH : ∀ p ∈ L, c p ∉ sUnits F S ⊔ locNorm F (b : F) S := by
    intro p hp hmem
    obtain ⟨u, hu, n, hn, hun⟩ := Subgroup.mem_sup.1 hmem
    rw [mem_locNorm_iff] at hn
    apply hl p hp
    refine ⟨u, b, ?_, ?_⟩
    · intro hu'
      apply hc1 p hp
      rw [← hun]
      exact mul_mem hu' (hn p (hover p hp))
    · intro q hqp
      by_cases hq : Over S q
      · have hu_eq : u = c p * n⁻¹ := by rw [← hun]; group
        rw [hu_eq]
        exact mul_mem (sqr_le_nrm q b (hc2 p hp q hq hqp)) (inv_mem (hn q hq))
      · exact mem_nrm_of_not_over hS hu hb hq
  have hprod : ∏ p ∈ L, c p ∈ sUnits F S ⊔ locNorm F (b : F) S := by
    have hx : a * ∏ p ∈ L, c p ∈ locNorm F (b : F) S := by
      rw [mem_locNorm_iff]
      intro q hq
      have h := hs_prod L c q b (fun hqL => hc1 q hqL)
        (fun p hp hpq => sqr_le_nrm q b (hc2 p hp q hq (Ne.symm hpq)))
      rw [← hs_eq_one_iff, hs_mul_left]
      by_cases hqL : q ∈ L
      · rw [if_pos hqL] at h
        rw [h, hs_eq_neg_one_iff.2 ((hL q).1 hqL)]
        simp
      · rw [if_neg hqL] at h
        rw [h, hs_eq_one_iff.2 (not_not.1 (mt (hL q).2 hqL))]
        simp
    have he : ∏ p ∈ L, c p = a⁻¹ * (a * ∏ p ∈ L, c p) := by group
    rw [he]
    exact mul_mem (inv_mem (Subgroup.mem_sup_left ha)) (Subgroup.mem_sup_right hx)
  exact (even_of_prod_mem hH L c hcH).1 hprod
end GlobalTheory.HilbertRecip
