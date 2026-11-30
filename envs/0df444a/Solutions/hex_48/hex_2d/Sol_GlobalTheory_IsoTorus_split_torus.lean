-- Prove2me | solution 1 for GlobalTheory.IsoTorus.split_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:24:57.098255+00:00
-- url     : https://prove2.me/submissions/0d44261a-1112-4a87-8300-23eff71a34d4

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_88.hex_10.Thm_GlobalTheory_IsoTorus_tor_P
import Theorems.hex_03.hex_5d.Thm_GlobalTheory_IsoTorus_Q_tor
import Theorems.hex_42.hex_54.Thm_GlobalTheory_IsoTorus_tor_tor
import Theorems.hex_3f.hex_27.Thm_GlobalTheory_IsoTorus_tor_one
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_IsoTorus_norm_tor_le
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_IsoTorus_tor_symm
import Theorems.hex_cc.hex_7d.Thm_GlobalTheory_IsoTorus_exp_tor
import Theorems.hex_3e.hex_7d.Thm_GlobalTheory_IsoTorus_tor_conj
import Theorems.hex_05.hex_ed.Thm_GlobalTheory_IsoTorus_mem_NW
import Theorems.hex_64.hex_29.Thm_GlobalTheory_IsoTorus_tor_comm
import Theorems.hex_59.hex_ab.Thm_GlobalTheory_IsoTorus_tendsto_UJ
import Theorems.hex_89.hex_af.Thm_GlobalTheory_IsoTorus_le_dOp
import Theorems.hex_61.hex_1e.Thm_GlobalTheory_IsoTorus_isotropic_proj
import Theorems.hex_16.hex_a2.Thm_GlobalTheory_IsoTorus_exists_iwasawa
import Theorems.hex_69.hex_e0.Thm_GlobalTheory_IsoTorus_perp_stable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace GlobalTheory.IsoTorus
variable {n : ℕ}
section Tor
variable {P Q : Matrix (Fin n) (Fin n) ℂ}
end Tor
private theorem tor_conjTranspose_of_hermitian {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : Pᴴ = P) (hQ : Qᴴ = Q) (c d : ℝ) :
    (tor P Q (c : ℂ) (d : ℂ))ᴴ = tor P Q c d := by
  simp [tor, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hP, hQ]
private theorem J_mul_tor_eq_tor_swap_mul_J {J P Q : Matrix (Fin n) (Fin n) ℂ} (hJP : J * P = Q * J) (hJQ : J * Q = P * J)
    (c d : ℂ) : J * tor P Q c d = tor P Q d c * J := by
  simp only [tor, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hJP, hJQ]
  abel
private theorem dOp_eq_log_norm (g : Matrix (Fin n) (Fin n) ℂ) : dOp g = Real.log ‖g‖ := rfl
private theorem log_le_of_le_exp' {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ Real.exp t) (ht : 0 ≤ t) : Real.log x ≤ t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact ht
  · exact (Real.log_le_log h hxt).trans (Real.log_exp t).le
end GlobalTheory.IsoTorus
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)), IsIsoC ε W → ∃ (a : ℝ → UJ ε) (Hm : Matrix (Fin n) (Fin n) ℂ), inP ε Hm ∧ (∀ s : ℝ, umat (a s) = NormedSpace.exp ((s : ℂ) • Hm)) ∧ (∀ s, dOp (umat (a s)) ≤ |s|) ∧ (∀ s, ∀ m ∈ NW ε W, a s * m * (a s)⁻¹ ∈ NW ε W ∧ |s| ≤ dOp (umat (m * a s))) ∧ (∀ m ∈ NW ε W, Filter.Tendsto (fun s => a s * m * (a s)⁻¹) Filter.atBot (nhds 1)) ∧ ∀ g : UJ ε, ∃ k : UJ ε, umat k ∈ Kset ε ∧ ∀ s, a s * g * (k⁻¹ * a s * k)⁻¹ * g⁻¹ ∈ NW ε W := by
  intro n ε W hW
  obtain ⟨hW0, hiso⟩ := hW
  obtain ⟨P, hPh, hPP, hPW⟩ := exists_proj W
  have hPJP : P * Jm ε * P = 0 := isotropic_proj hPh hPP hPW hiso
  have hJJ : Jm ε * Jm ε = 1 := Jm_mul_self ε
  have hJh : (Jm ε)ᴴ = Jm ε := Jm_conjTranspose ε
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Jm ε * P * Jm ε := ⟨_, rfl⟩
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJh, hPh, Matrix.mul_assoc]
  have hPQ : P * Q = 0 := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPJP, Matrix.zero_mul]
  have hQP : Q * P = 0 := by
    rw [hQ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPJP, Matrix.mul_zero]
  have hJP : Jm ε * P = Q * Jm ε := by
    rw [hQ, Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hJQ : Jm ε * Q = P * Jm ε := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hQQ : Q * Q = Q := by
    nth_rewrite 1 [hQ]
    rw [Matrix.mul_assoc, hJQ, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP, hQ, Matrix.mul_assoc]
  have hPs : IsStarProjection P := ⟨hPP, hPh⟩
  have hQs : IsStarProjection Q := ⟨hQQ, hQh⟩
  have e1 : ∀ s : ℝ, Complex.exp (s : ℂ) = ((Real.exp s : ℝ) : ℂ) := fun s => (Complex.ofReal_exp s).symm
  have e2 : ∀ s : ℝ, Complex.exp (-(s : ℂ)) = ((Real.exp (-s) : ℝ) : ℂ) := fun s => by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  have hcd : ∀ s : ℝ, Complex.exp (s : ℂ) * Complex.exp (-(s : ℂ)) = 1 := fun s => by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hdc : ∀ s : ℝ, Complex.exp (-(s : ℂ)) * Complex.exp (s : ℂ) = 1 := fun s => by
    rw [mul_comm, hcd]
  have hunit1 : ∀ s : ℝ, tor P Q (Complex.exp s) (Complex.exp (-s)) *
      tor P Q (Complex.exp (-s)) (Complex.exp s) = 1 := fun s => by
    rw [tor_tor hPP hQQ hPQ hQP, hcd, hdc, tor_one]
  have hunit2 : ∀ s : ℝ, tor P Q (Complex.exp (-s)) (Complex.exp s) *
      tor P Q (Complex.exp s) (Complex.exp (-s)) = 1 := fun s => by
    rw [tor_tor hPP hQQ hPQ hQP, hcd, hdc, tor_one]
  have hmem : ∀ s : ℝ, inUJ ε (tor P Q (Complex.exp s) (Complex.exp (-s))) := fun s => by
    show (tor P Q _ _)ᴴ * Jm ε * tor P Q _ _ = Jm ε
    rw [e1, e2, tor_conjTranspose_of_hermitian hPh hQh, Matrix.mul_assoc, J_mul_tor_eq_tor_swap_mul_J hJP hJQ, ← Matrix.mul_assoc,
      tor_tor hPP hQQ hPQ hQP, ← e1, ← e2, hcd, hdc, tor_one, Matrix.one_mul]
  obtain ⟨a, ha, hai⟩ : ∃ a : ℝ → UJ ε, (∀ s, umat (a s) = tor P Q (Complex.exp s) (Complex.exp (-s))) ∧
      ∀ s, umat (a s)⁻¹ = tor P Q (Complex.exp (-s)) (Complex.exp s) :=
    ⟨fun s => ⟨⟨_, _, hunit1 s, hunit2 s⟩, hmem s⟩, fun _ => rfl, fun _ => rfl⟩
  have hmul : ∀ x y : UJ ε, umat (x * y) = umat x * umat y := fun _ _ => rfl
  have hone : umat (1 : UJ ε) = 1 := rfl
  have hP0 : P ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have hx' := (hPW x).1 hx
    rw [h, Matrix.zero_mulVec] at hx'
    exact hx0 hx'.symm
  have hQ0 : Q ≠ 0 := by
    intro h
    apply hP0
    have hJQJ : Jm ε * Q * Jm ε = P := by
      rw [hJQ, Matrix.mul_assoc, hJJ, Matrix.mul_one]
    rw [← hJQJ, h, Matrix.mul_zero, Matrix.zero_mul]

  have hconj : ∀ s : ℝ, ∀ m ∈ NW ε W, umat (a s * m * (a s)⁻¹) - 1 =
      Complex.exp (s : ℂ) • (P * (umat m - 1) + (umat m - 1) * Q - (2 : ℂ) • (P * (umat m - 1) * Q)) +
        Complex.exp (s : ℂ) ^ 2 • (P * (umat m - 1) * Q) := by
    intro s m hm
    obtain ⟨h1, h2, h3⟩ := (mem_NW hPh hPP hPW m).1 hm
    rw [← hQ] at h2 h3
    rw [hmul, hmul, ha, hai, ← tor_conj hPP hQQ hPQ hQP h1 h2 h3 _ (Complex.exp (-(s : ℂ))),
      mul_sub, sub_mul, mul_one, hunit1]
  refine ⟨a, P - Q, ⟨?_, ?_⟩, fun s => ?_, fun s => ?_, fun s m hm => ⟨?_, ?_⟩, fun m hm => ?_, fun g => ?_⟩
  · show (P - Q)ᴴ * Jm ε + Jm ε * (P - Q) = 0
    rw [Matrix.conjTranspose_sub, hPh, hQh, sub_mul, mul_sub, hJP, hJQ]
    abel
  · rw [sub_mul, mul_sub, hJP, hJQ]
    abel
  · rw [ha]
    exact (exp_tor hPP hQQ hPQ hQP (s : ℂ)).symm
  · rw [dOp_eq_log_norm, ha, e1, e2]
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      exact log_le_of_le_exp' (norm_nonneg _) (norm_tor_le hPs hQs (Real.one_le_exp hs)
        (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le) hs
    · rw [abs_of_neg hs, tor_symm]
      exact log_le_of_le_exp' (norm_nonneg _) (norm_tor_le hQs hPs (Real.one_le_exp (by linarith))
        (Real.exp_le_one_iff.mpr hs.le) (Real.exp_pos _).le) (by linarith)
  · rw [mem_NW hPh hPP hPW, ← hQ]
    obtain ⟨h1, h2, h3⟩ := (mem_NW hPh hPP hPW m).1 hm
    rw [← hQ] at h2 h3
    rw [hconj s m hm]
    generalize umat m - 1 = X at h1 h2 h3
    have hPP' : ∀ Y, P * (P * Y) = P * Y := fun Y => by rw [← Matrix.mul_assoc, hPP]
    have hQQ' : ∀ Y, Q * (Q * Y) = Q * Y := fun Y => by rw [← Matrix.mul_assoc, hQQ]
    have hPQ' : ∀ Y, P * (Q * Y) = 0 := fun Y => by rw [← Matrix.mul_assoc, hPQ, Matrix.zero_mul]
    have hQP' : ∀ Y, Q * (P * Y) = 0 := fun Y => by rw [← Matrix.mul_assoc, hQP, Matrix.zero_mul]
    have h1' : ∀ Y, X * (P * Y) = 0 := fun Y => by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
    have h2' : ∀ Y, Q * (X * Y) = 0 := fun Y => by rw [← Matrix.mul_assoc, h2, Matrix.zero_mul]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, one_mul,
        mul_one, h1, h1', h2, h2', hPP, hQQ, hPQ, hQP, hPP', hQQ', hPQ', hQP', Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self, neg_zero] <;>
      module
  · obtain ⟨h1, h2, -⟩ := (mem_NW hPh hPP hPW m).1 hm
    rw [← hQ] at h2
    have hmP : umat m * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h1
    have hQm : Q * umat m = Q := by rwa [mul_sub, mul_one, sub_eq_zero] at h2
    rw [hmul, ha]
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      exact le_dOp hP0 (Or.inl (by rw [Matrix.mul_assoc, tor_P hPP hQP, mul_smul_comm, hmP]))
    · rw [abs_of_neg hs]
      refine le_dOp (s := -s) hQ0 (Or.inr ?_)
      rw [← Matrix.mul_assoc, hQm, Q_tor hQQ hQP, Complex.ofReal_neg]
  · apply tendsto_UJ
    rw [hone]
    have hc : Filter.Tendsto (fun s : ℝ => Complex.exp (s : ℂ)) Filter.atBot (nhds 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
      simpa [Function.comp_def, Complex.ofReal_exp] using this
    have hlim := (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ))).add
      ((hc.smul_const (P * (umat m - 1) + (umat m - 1) * Q - (2 : ℂ) • (P * (umat m - 1) * Q))).add
        ((hc.pow 2).smul_const (P * (umat m - 1) * Q)))
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hlim
    refine hlim.congr fun s => ?_
    rw [← hconj s m hm, add_sub_cancel]
  · obtain ⟨k, hk, hp1, hp2⟩ := exists_iwasawa hPh hPP hPJP g
    refine ⟨k, hk, fun s => ?_⟩
    have hgrp : a s * g * (k⁻¹ * a s * k)⁻¹ * g⁻¹ = a s * (g * k⁻¹) * (a s)⁻¹ * (g * k⁻¹)⁻¹ := by group
    have hq1 := perp_stable hPh (g * k⁻¹) hp2
    have hq2 := perp_stable hPh (g * k⁻¹)⁻¹ (by rw [inv_inv]; exact hp1)
    rw [← hQ] at hq1 hq2
    have hpq : umat (g * k⁻¹) * umat (g * k⁻¹)⁻¹ = 1 := by rw [← hmul, mul_inv_cancel, hone]
    rw [hgrp, mem_NW hPh hPP hPW, ← hQ, hmul, hmul, hmul, ha, hai]
    exact tor_comm hPP hQQ hPQ hQP hpq hp1 hp2 hq1 hq2 (hcd s)
end GlobalTheory.IsoTorus
