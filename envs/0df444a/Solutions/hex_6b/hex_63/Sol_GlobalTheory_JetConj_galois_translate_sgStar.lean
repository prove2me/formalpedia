-- Prove2me | solution 1 for GlobalTheory.JetConj.galois_translate_sgStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:07:01.489063+00:00
-- url     : https://prove2.me/submissions/19a330f0-7abb-420e-bc2e-4a3a62426b5c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SecondDerivSigmaProductAtZero
import Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslate
import Theorems.hex_29.hex_44.Thm_GlobalTheory_JetConj_exists_periodPair
import Theorems.hex_81.hex_14.Thm_GlobalTheory_JetConj_isSigmaLike_sgStar
import Theorems.hex_cf.hex_55.Thm_GlobalTheory_JetConj_differentiable_U1
import Theorems.hex_bb.hex_e8.Thm_GlobalTheory_JetConj_thetaTranslate_canonicalOddTheta_of_half_mem
import Theorems.hex_ce.hex_64.Thm_GlobalTheory_JetConj_translate_facts
import Theorems.hex_4c.hex_51.Thm_GlobalTheory_JetConj_taylorCoeff_mem_iff_iteratedDeriv_mem
import Theorems.hex_8b.hex_1e.Thm_GlobalTheory_JetConj_mem_graph_iff_cj
import Theorems.hex_bd.hex_68.Thm_GlobalTheory_JetConj_pair_iteratedDeriv_iff
import Theorems.hex_e5.hex_18.Thm_GlobalTheory_JetConj_mem_graph_val
import Theorems.hex_c2.hex_8b.Thm_GlobalTheory_JetConj_exists_periodPair_lamConj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_49.hex_4b.Thm_GlobalTheory_ConjPoint_galStar_holds
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_73.hex_a5.Thm_GlobalTheory_JetConj_IsSigmaLike_divQuot_ne
import Theorems.hex_c8.hex_46.Thm_GlobalTheory_JetConj_JetRel_comp_mul
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_JetConj_JetRel_of_comp_mul
import Theorems.hex_38.hex_a4.Thm_GlobalTheory_JetConj_JetRel_of_mul
import Theorems.hex_e6.hex_34.Thm_GlobalTheory_JetConj_JetRel_of_pow
import Theorems.hex_e8.hex_8f.Thm_GlobalTheory_JetConj_JetRel_pow
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_be.hex_8b.Thm_GlobalTheory_JetConj_isFieldGraph_graph
import Theorems.hex_e6.hex_2c.Thm_GlobalTheory_JetConj_jetRel_divQuot
import Theorems.hex_2f.hex_33.Thm_GlobalTheory_JetConj_pair_mul
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_JetConj_pair_natCast
import Theorems.hex_ae.hex_1f.Thm_GlobalTheory_JetConj_pair_sub
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
import Theorems.hex_13.hex_a9.Thm_GlobalTheory_OddTheta_exists_periodPair
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_QuadraticZeta_exists_periodPair
import Theorems.hex_16.hex_d6.Thm_GlobalTheory_T_galois_taylorSeries_canonicalOddTheta_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Filter Topology PeriodPair
open GlobalTheory GlobalTheory.JetConj
variable {Λ : AddSubgroup ℂ} {L : PeriodPair}
namespace GlobalTheory.JetConj
theorem _root_.solution : ∀ D : D7, gal1 D := by
  intro D cc δ hc M ρ hK h2 h3 x x' m hm hmx hA hM n
  have hlat := (GlobalTheory.CurveLattice.lattice_of_curve D (GlobalTheory.InducedType.induced_type D).1 cc δ hc).1
  have hsg := GlobalTheory.T.galois_taylorSeries_canonicalOddTheta_all D cc δ hc M ρ hK h2 h3
  have hst := (GlobalTheory.ConjPoint.galStar_holds D cc δ hc M ρ hK h2 h3).2.2.2.2.2.1
  generalize lamOf D cc δ = Λ at *
  obtain ⟨L, hL⟩ := exists_periodPair hlat
  obtain ⟨L', hL', hg⟩ := exists_periodPair_lamConj hL ρ h2 h3
  have hm2 : ((2 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hm3 : ((2 * m ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * m ^ 2 ≠ 0)
  unfold Adp1 at hA
  obtain ⟨u, rfl⟩ : ∃ u, x = (2 * m : ℕ) * u := ⟨x / (2 * m : ℕ), by field_simp⟩
  obtain ⟨u', rfl⟩ : ∃ u, x' = (2 * m : ℕ) * u := ⟨x' / (2 * m : ℕ), by field_simp⟩
  rw [mul_div_cancel_left₀ _ hm2, mul_div_cancel_left₀ _ hm2] at hA
  have hN : ((m ^ 2 : ℕ) : ℂ) * u ∈ Λ := by
    convert hmx using 1
    push_cast
    ring
  have hN' := (hst (m ^ 2) u u' hA).1 hN
  have half : ∀ {Λ : AddSubgroup ℂ} {u : ℂ}, u ∈ Λ → ((2 * m : ℕ) : ℂ) * u / 2 ∈ Λ := by
    intro Λ u hu
    have := Λ.nsmul_mem hu m
    convert this using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  rcases hA with ⟨hu, hu'⟩ | ⟨hu, hu', p1, p2, p3, p4⟩
  · rw [thetaTranslate_canonicalOddTheta_of_half_mem hL (half hu)] at hM ⊢
    rw [thetaTranslate_canonicalOddTheta_of_half_mem hL' (half hu')]
    exact hsg hM n
  have H := isSigmaLike_sgStar hL
  have H' := isSigmaLike_sgStar hL'
  obtain ⟨-, -, -, -, e, -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L Λ hL
  obtain ⟨-, -, -, -, e', -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L' _ hL'
  rw [(e u hu).1] at p1 p3
  rw [(e u hu).2] at p2 p4
  rw [(e' u' hu').1] at p3
  rw [(e' u' hu').2] at p4
  have hS := isFieldGraph_graph M ρ
  have hS0 := isFieldGraph_graph M M.val
  have huL : u ∉ L.lattice := mt (hL u).2 hu
  have ψ := jetRel_divQuot hS H H' huL (mt (hL' u').2 hu') hg
    (mem_graph_iff_cj.2 ⟨p1, p3.symm⟩) (mem_graph_iff_cj.2 ⟨p2, p4.symm⟩)
  have ψ0 := jetRel_divQuot hS0 H H huL huL (mem_graph_val.2 (mem_graph_iff_cj.1 hg).1)
    (mem_graph_val.2 p1) (mem_graph_val.2 p2)
  obtain ⟨k, hk⟩ : ∃ k, m ^ 2 = k + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  obtain ⟨K, a1, a2, a3, a4, a5⟩ := translate_facts hL hu hk hN
  obtain ⟨K', b1, -, b3, b4, b5⟩ := translate_facts hL' hu' hk hN'
  have dG := differentiable_U1 (Λ := Λ) H.diff ((2 * m : ℕ) * u)
  have dG' := differentiable_U1 (Λ := lamConj M ρ Λ) H'.diff ((2 * m : ℕ) * u')

  have G0 : JetRel (graph M M.val) (U1 Λ ((2 * m : ℕ) * u) (sgStar Λ)) (U1 Λ ((2 * m : ℕ) * u) (sgStar Λ)) :=
    ⟨dG.analyticAt 0, dG.analyticAt 0, fun n => mem_graph_val.2 (taylorCoeff_mem_iff_iteratedDeriv_mem.1 (hM n))⟩
  have K0 : JetRel (graph M M.val) K K :=
    JetRel.of_mul hS0 a1 a1 (ψ0 (2 * m)) (H.divQuot_ne huL (by omega))
      ((G0.comp_mul dG dG (pair_natCast _ _)).congr a3 a3)
  have s0 : JetRel (graph M M.val) (sgStar Λ) (sgStar Λ) :=
    JetRel.of_comp_mul hS0 H.diff H.diff hm3 (pair_natCast _ _)
      (((K0.pow _).mul (ψ0 _)).congr a4.symm a4.symm)
  have sM : ∀ n, coef1 (sgStar Λ) n ∈ M := fun n => taylorCoeff_mem_iff_iteratedDeriv_mem.2 (mem_graph_val.1 (s0.2.2 n))
  have s1 : JetRel (graph M ρ) (sgStar Λ) (sgStar (lamConj M ρ Λ)) :=
    ⟨H.diff.analyticAt 0, H'.diff.analyticAt 0, fun n =>
      (pair_iteratedDeriv_iff hS).2 (mem_graph_iff_cj.2 ⟨sM n, hsg sM n⟩)⟩
  have K2 : JetRel (graph M ρ) (fun z => K z ^ (m ^ 2)) (fun z => K' z ^ (m ^ 2)) :=
    JetRel.of_mul hS (a1.fun_pow _) (b1.fun_pow _) (ψ (2 * m ^ 2)) (H.divQuot_ne huL (by positivity))
      ((s1.comp_mul H.diff H'.diff (pair_natCast _ _)).congr a4 b4)
  have K1 : JetRel (graph M ρ) K K' :=
    JetRel.of_pow hS a1 b1 (by positivity) K2 (by
      rw [a5, b5]
      exact pair_mul (pair_sub (Subring.zero_mem _) (ψ k).zero) (hS.2 _ _ (ψ (k + 2)).zero)) a2
  have G1 := JetRel.of_comp_mul hS dG dG' hm2 (pair_natCast _ _) ((K1.mul (ψ _)).congr a3.symm b3.symm)
  exact (mem_graph_iff_cj.1 ((pair_iteratedDeriv_iff hS).1 (G1.2.2 n))).2
end GlobalTheory.JetConj
