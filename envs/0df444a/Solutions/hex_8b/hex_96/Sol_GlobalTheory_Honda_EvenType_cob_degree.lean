-- Prove2me | solution 1 for GlobalTheory.Honda.EvenType.cob_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:50:49.930143+00:00
-- url     : https://prove2.me/submissions/99c9aebd-adca-45ff-979f-6da9a8bfa77a

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_Honda_EvenType_ord_add
import Theorems.hex_98.hex_45.Thm_GlobalTheory_Honda_EvenType_ord_subst_sub
import Theorems.hex_62.hex_50.Thm_GlobalTheory_Honda_EvenType_norm_sub_le_of
import Theorems.hex_b3.hex_16.Thm_GlobalTheory_Honda_EvenType_norm_coeff_subst_sub
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_44.hex_7f.Thm_Formalism_FG_KeyVAux_norm_sub_le_of
import Theorems.hex_b6.hex_46.Thm_Formalism_HermitianLattices_IntegralLatticeDensity_LemE_coeff_add_pow
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_81.hex_33.Thm_Formalism_L2_Th1_C_Pts_coeff_one_linv
import Theorems.hex_dc.hex_14.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_add_l
import Theorems.hex_4a.hex_25.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_fadd
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_f8.hex_52.Thm_Formalism_LT_InverseIntegralClassesKeyFacts_norm_sub_le_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
namespace GlobalTheory.Honda.EvenType
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (l : ℕ) (f e : K⟦X⟧), IntLog f e → ∀ (h : K⟦X⟧), (∀ m, ‖MvPowerSeries.coeff m (Formalism.L2.Th1.C.be0 f e h (MvPowerSeries.X (0 : Fin 2)) (MvPowerSeries.X (1 : Fin 2)))‖ ≤ ‖(l : K)‖) → ∀ n : ℕ, (∀ m < n, ‖coeff m h‖ ≤ ‖(l : K)‖) → ∀ k : ℕ, 0 < k → k < n → ‖coeff n h * (n.choose k : K)‖ ≤ ‖(l : K)‖ := by
  intro K _ _ l f e hf h hb n hlow k hk0 hkn
  classical
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) = 0 :=
    MvPowerSeries.constantCoeff_X 0
  have h1 : MvPowerSeries.constantCoeff (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) = 0 :=
    MvPowerSeries.constantCoeff_X 1
  have hp := hf.1
  obtain ⟨d, hd0, hd1⟩ : ∃ d : Fin 2 →₀ ℕ, d 0 = k ∧ d 1 = n - k :=
    ⟨Finsupp.single 0 k + Finsupp.single 1 (n - k), by simp, by simp⟩
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; omega
  have hord : (2 : ℕ∞) ≤ (fadd f e (MvPowerSeries.X (0 : Fin 2)) (MvPowerSeries.X (1 : Fin 2)) -
      (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2))).order := by
    have a1 := ord_subst_sub hp.2.2.1 (Pts.coeff_one_linv hp) (Pts.constantCoeff_add_l hp h0 h1)
    have a2 := ord_add (ord_add a1 (ord_subst_sub hp.1 hp.2.1 h0)) (ord_subst_sub hp.1 hp.2.1 h1)
    convert a2 using 2
    rw [fadd]; ring
  have key := norm_coeff_subst_sub (norm_nonneg (l : K)) (Pts.constantCoeff_fadd hp h0 h1)
    (by rw [map_add, h0, h1, add_zero]) hord hf.2.2 h d (by rwa [hdeg])
  have hch : MvPowerSeries.coeff d ((MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
      MvPowerSeries (Fin 2) K) ^ n) = (n.choose k : K) := by
    rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_add, ← MvPolynomial.coe_pow,
      MvPolynomial.coeff_coe, MvPolynomial.coeff_add_pow, if_pos, hd0]
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp only; omega
  have hX : ∀ s : Fin 2, MvPowerSeries.coeff d (h.subst (MvPowerSeries.X s : MvPowerSeries (Fin 2) K)) = 0 := by
    intro s
    rw [coeff_subst (HasSubst.X s)]
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    rw [MvPowerSeries.coeff_X_pow, if_neg, smul_zero]
    rintro rfl
    fin_cases s
    · simp at hd1; omega
    · simp at hd0; omega
  have hb' := hb d
  rw [be0, map_sub, map_sub, hX, hX, sub_zero, sub_zero] at hb'
  rw [hdeg, hch] at key
  simpa using norm_sub_le_of hb' key
end GlobalTheory.Honda.EvenType
