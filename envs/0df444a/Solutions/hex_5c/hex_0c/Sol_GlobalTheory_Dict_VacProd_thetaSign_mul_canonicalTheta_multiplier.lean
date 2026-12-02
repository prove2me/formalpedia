-- Prove2me | solution 1 for GlobalTheory.Dict.VacProd.thetaSign_mul_canonicalTheta_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:54.440389+00:00
-- url     : https://prove2.me/submissions/0f361c66-062c-4460-9fee-5f9bb054ba26

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_17.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLatticeStatement
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Theorems.hex_01.hex_cc.Thm_GlobalTheory_Dict_VacProd_thetaSignExpEF_add_selfDual_lattice
import Theorems.hex_85.hex_34.Thm_GlobalTheory_Dict_VacProd_EF_sum
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_SW_TensLat_EF_eq_bilin
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.VacProd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
private theorem canMult_add_add (a b : Fin g → ℝ) (m n m' n' : Fin g → ℤ) :
    GlobalTheory.CanTh.canMult a b (m + m') (n + n') = GlobalTheory.CanTh.canMult a b m n * GlobalTheory.CanTh.canMult a b m' n' *
      cexp (Real.pi * I * ((m ⬝ᵥ n' + m' ⬝ᵥ n : ℤ) : ℂ)) := by
  unfold GlobalTheory.CanTh.canMult
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Pi.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib]
  push_cast
  ring
end GlobalTheory.Dict.VacProd
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacProd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.VacProd
theorem _root_.solution {L : Lt E r} (hL : SelfD X L) {w : E} (hw : IsIntegral ℤ w) (hw1 : w + cc w = 1)
    {b : Fin g ⊕ Fin g → (Fin r → E)} (hbL : ∀ m : Fin g ⊕ Fin g → ℤ, ∑ j, m j • b j ∈ L)
    (hb : ∀ i j, EF X (b i) (b j) = -(omegaStd (Pi.single i 1) (Pi.single j 1) : ℤ))
    {a₁ a₂ : Fin g → ℝ} (h₁ : ∀ k, (a₁ k : ℂ) = 0 ∨ (a₁ k : ℂ) = 1 / 2)
    (he : ∀ i, eps1 X w (b (Sum.inl i)) = cexp (2 * Real.pi * I * a₁ i) ∧
      eps1 X w (b (Sum.inr i)) = cexp (2 * Real.pi * I * a₂ i)) (m : Fin g ⊕ Fin g → ℤ) :
    eps1 X w (∑ j, m j • b j) * CanTh.canMult a₁ a₂ (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)) = 1 := by
  have hbL' : ∀ m : Fin g ⊕ Fin g → ℤ, ∑ j, m j • b j ∈ L := hbL
  let P : (Fin g ⊕ Fin g → ℤ) → ℂ := fun m => eps1 X w (∑ j, m j • b j) *
    GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i))
  have hP0 : P 0 = 1 := by
    simp only [P, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    unfold GlobalTheory.Dict.eps1 GlobalTheory.CanTh.canMult
    simp [GlobalTheory.SW.TensLat.EF_eq_bilin, dotProduct]
  have hadd : ∀ m m', P (m + m') = P m * P m' := by
    intro m m'
    have hE : cexp (-(Real.pi * I * ((EF X (∑ j, m j • b j) (∑ j, m' j • b j) : ℚ) : ℂ))) *
        cexp (Real.pi * I * (((fun i => m (Sum.inl i)) ⬝ᵥ (fun i => m' (Sum.inr i)) +
          (fun i => m' (Sum.inl i)) ⬝ᵥ (fun i => m (Sum.inr i)) : ℤ) : ℂ)) = 1 := by
      rw [EF_sum hb, ← Complex.exp_add, ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(fun i => m (Sum.inl i)) ⬝ᵥ (fun i => m' (Sum.inr i)), ?_⟩
      have hc : ∑ i, (m (Sum.inr i) : ℂ) * (m' (Sum.inl i) : ℂ) =
          ∑ i, (m' (Sum.inl i) : ℂ) * (m (Sum.inr i) : ℂ) :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      simp only [omegaStd, dotProduct]
      push_cast
      rw [Finset.sum_sub_distrib, hc]
      ring
    have h1 : eps1 X w (∑ j, (m + m') j • b j) = eps1 X w (∑ j, m j • b j) * eps1 X w (∑ j, m' j • b j) *
        cexp (-(Real.pi * I * ((EF X (∑ j, m j • b j) (∑ j, m' j • b j) : ℚ) : ℂ))) := by
      have hs : ∑ j, (m + m') j • b j = ∑ j, m j • b j + ∑ j, m' j • b j := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hs]
      exact thetaSignExpEF_add_selfDual_lattice hL hw hw1 (hbL' m) (hbL' m')
    have h2 : GlobalTheory.CanTh.canMult a₁ a₂ (fun i => (m + m') (Sum.inl i)) (fun i => (m + m') (Sum.inr i)) =
        GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)) *
        GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m' (Sum.inl i)) (fun i => m' (Sum.inr i)) *
        cexp (Real.pi * I * (((fun i => m (Sum.inl i)) ⬝ᵥ (fun i => m' (Sum.inr i)) +
          (fun i => m' (Sum.inl i)) ⬝ᵥ (fun i => m (Sum.inr i)) : ℤ) : ℂ)) :=
      canMult_add_add a₁ a₂ _ _ _ _
    show eps1 X w (∑ j, (m + m') j • b j) *
        GlobalTheory.CanTh.canMult a₁ a₂ (fun i => (m + m') (Sum.inl i)) (fun i => (m + m') (Sum.inr i)) =
      (eps1 X w (∑ j, m j • b j) * GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i))) *
      (eps1 X w (∑ j, m' j • b j) * GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m' (Sum.inl i)) (fun i => m' (Sum.inr i)))
    rw [h1, h2]
    linear_combination (eps1 X w (∑ j, m j • b j) * eps1 X w (∑ j, m' j • b j) *
      GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)) *
      GlobalTheory.CanTh.canMult a₁ a₂ (fun i => m' (Sum.inl i)) (fun i => m' (Sum.inr i))) * hE
  have hbase : ∀ j, P (Pi.single j 1) = 1 := by
    intro j
    have hB : ∑ k, (Pi.single j (1 : ℤ) : Fin g ⊕ Fin g → ℤ) k • b k = b j := by
      simp [Pi.single_apply]
    show eps1 X w (∑ k, (Pi.single j (1 : ℤ) : Fin g ⊕ Fin g → ℤ) k • b k) * _ = 1
    rw [hB]
    rcases j with i | i
    · have hc : GlobalTheory.CanTh.canMult a₁ a₂
          (fun i' => (Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) (Sum.inl i'))
          (fun i' => (Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) (Sum.inr i')) =
          cexp (2 * Real.pi * I * a₁ i) := by
        unfold GlobalTheory.CanTh.canMult
        congr 1
        simp [dotProduct, Pi.single_apply]
      rw [hc, (he i).1, ← Complex.exp_add]
      rcases h₁ i with h | h
      · rw [h]; simp
      · rw [h, Complex.exp_eq_one_iff]; exact ⟨1, by push_cast; ring⟩
    · have hc : GlobalTheory.CanTh.canMult a₁ a₂
          (fun i' => (Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) (Sum.inl i'))
          (fun i' => (Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) (Sum.inr i')) =
          cexp (-(2 * Real.pi * I * a₂ i)) := by
        unfold GlobalTheory.CanTh.canMult
        congr 1
        simp [dotProduct, Pi.single_apply]
      rw [hc, (he i).2, ← Complex.exp_add, Complex.exp_eq_one_iff]
      exact ⟨0, by push_cast; ring⟩
  have hsingle : ∀ j (k : ℤ), P (Pi.single j k) = 1 := by
    intro j k
    induction k using Int.induction_on with
    | zero => simpa using hP0
    | succ k ih =>
      rw [show (Pi.single j ((k : ℤ) + 1) : Fin g ⊕ Fin g → ℤ) = Pi.single j (k : ℤ) + Pi.single j 1 from
        Pi.single_add _ _ _, hadd, ih, hbase j, _root_.one_mul]
    | pred k ih =>
      have hk := hadd (Pi.single j (-(k : ℤ) - 1)) (Pi.single j 1)
      rw [← Pi.single_add, sub_add_cancel, ih, hbase j, _root_.mul_one] at hk
      exact hk.symm
  have hfin : ∀ s : Finset (Fin g ⊕ Fin g), P (∑ j ∈ s, Pi.single j (m j)) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hP0
    | @insert j s hj ih => rw [Finset.sum_insert hj, hadd, hsingle, ih, _root_.one_mul]
  have hm := hfin Finset.univ
  rwa [Finset.univ_sum_single] at hm
end GlobalTheory.Dict.VacProd
