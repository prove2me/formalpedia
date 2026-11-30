-- Prove2me | solution 1 for GlobalTheory.Boost.boost_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:19:53.058841+00:00
-- url     : https://prove2.me/submissions/009bf5fd-2c07-4280-a504-48cce3fa36a0

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_85.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidt
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_Boost_vmv_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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



set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.Boost
namespace GlobalTheory.Boost
theorem _root_.solution : ∀ (m : ℕ) (ε : Fin m → Bool) (a b : Fin m → ℂ), (∀ i, ε i = false → a i = 0) → (∀ i, ε i = true → b i = 0) → ∑ i, ‖a i‖ ^ 2 = 1 + ∑ i, ‖b i‖ ^ 2 → ∃ A ∈ UJset ε, (∀ i, ∑ j, A i j * a j = (Real.sqrt (∑ j, ‖a j‖ ^ 2) : ℂ) * (a i + b i)) ∧ hsn A ^ 2 ≤ (m : ℝ) + 2 * ∑ i, ‖a i + b i‖ ^ 2 := by
  intro m ε a b ha hb hn
  set c2 : ℝ := ∑ j, ‖a j‖ ^ 2 with hc2
  set nb : ℝ := ∑ j, ‖b j‖ ^ 2 with hnb
  have hnb0 : 0 ≤ nb := Finset.sum_nonneg fun _ _ => by positivity
  have hc1 : 1 ≤ c2 := by linarith
  have hJa : Jm ε *ᵥ a = a := by
    ext i; simp only [Jm, mulVec_diagonal]
    cases h : ε i <;> simp [ha i, h]
  have hJb : Jm ε *ᵥ b = -b := by
    ext i; simp only [Jm, mulVec_diagonal]
    cases h : ε i <;> simp [hb i, h]
  have hJa' : ∀ w, star a ⬝ᵥ (Jm ε *ᵥ w) = star a ⬝ᵥ w := by
    intro w; simp only [Jm, mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : ε i <;> simp [ha i, h]
  have hJb' : ∀ w, star b ⬝ᵥ (Jm ε *ᵥ w) = -(star b ⬝ᵥ w) := by
    intro w; simp only [Jm, mulVec_diagonal, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : ε i <;> simp [hb i, h]
  have haa : star a ⬝ᵥ a = (c2 : ℂ) := by
    simp only [dotProduct, hc2, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast; rfl
  have hbb : star b ⬝ᵥ b = (c2 : ℂ) - 1 := by
    have : star b ⬝ᵥ b = (nb : ℂ) := by
      simp only [dotProduct, hnb, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [this, hn]; push_cast; ring
  have hab : star a ⬝ᵥ b = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases h : ε i <;> simp [ha i, hb i, h]
  have hba : star b ⬝ᵥ a = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases h : ε i <;> simp [ha i, hb i, h]

  set s : ℝ := Real.sqrt c2 with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hc1
  have hss : s ^ 2 = c2 := Real.sq_sqrt (by linarith)
  set S : ℂ := (s : ℂ) with hS
  have hS0 : S ≠ 0 := by rw [hS]; exact_mod_cast (by linarith : s ≠ 0)
  have hS1 : S + 1 ≠ 0 := by rw [hS]; exact_mod_cast (by linarith : s + 1 ≠ 0)
  have hSS : S ^ 2 = (c2 : ℂ) := by rw [hS]; exact_mod_cast hss
  set α : ℂ := (S - 1) / S ^ 2 with hα
  set β : ℂ := 1 / (S + 1) with hβ
  set γ : ℂ := 1 / S with hγ
  have hsα : star α = α := by simp [hα, hS, Complex.conj_ofReal]
  have hsβ : star β = β := by simp [hβ, hS, Complex.conj_ofReal]
  have hsγ : star γ = γ := by simp [hγ, hS, Complex.conj_ofReal]
  set A : Matrix (Fin m) (Fin m) ℂ := 1 + α • vecMulVec a (star a) + β • vecMulVec b (star b) + γ • (vecMulVec b (star a) + vecMulVec a (star b)) with hA
  have hmul : ∀ w, A *ᵥ w = w + (α * (star a ⬝ᵥ w) + γ * (star b ⬝ᵥ w)) • a + (β * (star b ⬝ᵥ w) + γ * (star a ⬝ᵥ w)) • b := by
    intro w
    simp only [hA, add_mulVec, smul_mulVec, one_mulVec, vmv_mulVec]
    module
  have hherm : Aᴴ = A := by
    simp only [hA, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_vecMulVec, star_star, hsα, hsβ, hsγ]
    rw [add_comm (vecMulVec a (star b))]
  have hU : A ∈ UJset ε := by
    show Aᴴ * Jm ε * A = Jm ε
    rw [hherm, Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, hmul, hmul]
    simp only [mulVec_add, mulVec_smul, hJa, hJb, dotProduct_add, dotProduct_smul, dotProduct_neg, hJa', hJb', haa, hbb, hab, hba, smul_eq_mul]
    set p := star a ⬝ᵥ v
    set q := star b ⬝ᵥ v
    have hX : α * p + γ * q + α * (p + (α * p + γ * q) * (c2 : ℂ)) + γ * (-q - (β * q + γ * p) * ((c2 : ℂ) - 1)) = 0 := by
      rw [hα, hβ, hγ, ← hSS]; field_simp; ring
    have hY : -(β * q + γ * p) + β * (-q - (β * q + γ * p) * ((c2 : ℂ) - 1)) + γ * (p + (α * p + γ * q) * (c2 : ℂ)) = 0 := by
      rw [hα, hβ, hγ, ← hSS]; field_simp; ring
    linear_combination (norm := module) hX • a + hY • b

  have hAa : A *ᵥ a = S • (a + b) := by
    rw [hmul, haa, hba]
    have e1 : α * (c2 : ℂ) + 1 = S := by rw [hα, ← hSS]; field_simp; try ring
    have e2 : γ * (c2 : ℂ) = S := by rw [hγ, ← hSS]; field_simp; try ring
    linear_combination (norm := module) e1 • a + e2 • b
  have hsq : A * A = 1 + (2 * α + α ^ 2 * (c2 : ℂ) + γ ^ 2 * ((c2 : ℂ) - 1)) • vecMulVec a (star a)
      + (2 * β + β ^ 2 * ((c2 : ℂ) - 1) + γ ^ 2 * (c2 : ℂ)) • vecMulVec b (star b)
      + (2 * γ + α * γ * (c2 : ℂ) + γ * β * ((c2 : ℂ) - 1)) • (vecMulVec a (star b) + vecMulVec b (star a)) := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, hmul, hmul]
    simp only [add_mulVec, smul_mulVec, one_mulVec, vmv_mulVec, dotProduct_add, dotProduct_smul, haa, hbb, hab, hba, smul_eq_mul]
    module
  have htr : trace (A * A) = (m : ℂ) + 4 * (c2 : ℂ) - 4 := by
    have e1 : a ⬝ᵥ star a = (c2 : ℂ) := by rw [dotProduct_comm]; exact haa
    have e2 : b ⬝ᵥ star b = (c2 : ℂ) - 1 := by rw [dotProduct_comm]; exact hbb
    have e3 : a ⬝ᵥ star b = 0 := by rw [dotProduct_comm]; exact hba
    have e4 : b ⬝ᵥ star a = 0 := by rw [dotProduct_comm]; exact hab
    rw [hsq]
    simp only [trace_add, trace_smul, trace_one, trace_vecMulVec, Fintype.card_fin, smul_eq_mul, e1, e2, e3, e4]
    rw [hα, hβ, hγ, ← hSS]; field_simp; try ring
  have hT : ∑ i, ∑ j, ‖A i j‖ ^ 2 = (m : ℝ) + 4 * c2 - 4 := by
    have : ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) = trace (A * A) := by
      push_cast
      simp only [trace, Matrix.diag, mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.mul_conj']
      congr 1
      have := congrFun (congrFun hherm j) i
      rw [conjTranspose_apply] at this
      show _ = A j i
      exact this
    rw [htr] at this
    exact_mod_cast this
  have hab2 : ∑ i, ‖a i + b i‖ ^ 2 = c2 + nb := by
    rw [hc2, hnb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : ε i <;> simp [ha i, hb i, h]
  refine ⟨A, hU, fun i => ?_, ?_⟩
  · have := congrFun hAa i
    rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
    exact this
  · have h0 : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    unfold hsn
    rw [Real.sq_sqrt h0, hT, hab2]
    linarith
end GlobalTheory.Boost
