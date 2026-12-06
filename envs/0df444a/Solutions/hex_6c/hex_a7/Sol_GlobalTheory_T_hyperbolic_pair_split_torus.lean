-- Prove2me | solution 1 for GlobalTheory.T.hyperbolic_pair_split_torus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:16:31.205456+00:00
-- url     : https://prove2.me/submissions/799c013a-ce35-42e1-b4fc-aac9f3eaf897

import Mathlib
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorusStatement
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_IwDelta_detOn_eq_one
import Theorems.hex_cd.hex_6e.Thm_GlobalTheory_SplitTorus_act
import Theorems.hex_0d.hex_7b.Thm_GlobalTheory_SplitTorus_act_col
import Theorems.hex_ca.hex_8e.Thm_GlobalTheory_SplitTorus_bJ_pq
import Theorems.hex_09.hex_c3.Thm_GlobalTheory_SplitTorus_bJ_qp
import Theorems.hex_4e.hex_9f.Thm_GlobalTheory_SplitTorus_bJ_smul_left
import Theorems.hex_55.hex_e0.Thm_GlobalTheory_SplitTorus_bJ_smul_right
import Theorems.hex_49.hex_98.Thm_GlobalTheory_SplitTorus_bJ_transfer
import Theorems.hex_09.hex_98.Thm_GlobalTheory_SplitTorus_bJ_twist
import Theorems.hex_2e.hex_b4.Thm_GlobalTheory_SplitTorus_col_ne_zero
import Theorems.hex_42.hex_91.Thm_GlobalTheory_SplitTorus_comm_J
import Theorems.hex_61.hex_de.Thm_GlobalTheory_SplitTorus_conjT_eq
import Theorems.hex_b2.hex_cb.Thm_GlobalTheory_SplitTorus_first_flag_space_one_dimensional
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SplitTorus_jm_jm_mulVec
import Theorems.hex_94.hex_35.Thm_GlobalTheory_SplitTorus_jm_mul_self
import Theorems.hex_cc.hex_6f.Thm_GlobalTheory_SplitTorus_jm_swap
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_SplitTorus_lie_H
import Theorems.hex_24.hex_c3.Thm_GlobalTheory_SplitTorus_lie_algebra_split_torus_generator
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_SplitTorus_mat_ext
import Theorems.hex_49.hex_8e.Thm_GlobalTheory_SplitTorus_toM_expG_conj
import Theorems.hex_64.hex_bb.Thm_P2M_GlobalTheory_SplitTorus_mem_flagM__2327f5787457
import Theorems.hex_e3.hex_7a.Thm_P2M_GlobalTheory_SplitTorus_uMat_mul__6db34dd5845d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
section
variable {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
include hP hpq hG
theorem central {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (h : 0 < a) (hW : IsIsoFlag ε j W)
    (hj : j ⟨0, h⟩ = 1) (he : P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩) {c : ℂ}
    (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d : Fin n → ℂ) (l : ℂ) (hdp : d p = l) (hdq : d q = l) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1)
    (g : Formalism.REAL.UJ ε) (hg : uMat g = P * diagonal d * P⁻¹) (m : Formalism.REAL.UJ ε) (hm : m ∈ leviOne ε W) :
    g * m = m * g := by
  have hmF : m ∈ flagM ε W := hm.1
  have hkF : m⁻¹ ∈ flagM ε W := ((leviOne ε W).inv_mem hm).1
  have hMK : uMat m * uMat m⁻¹ = 1 := by rw [← uMat_mul', mul_inv_cancel]; rfl
  have hKM : uMat m⁻¹ * uMat m = 1 := by rw [← uMat_mul', inv_mul_cancel]; rfl
  have hMJ : (uMat m)ᴴ * Jm ε * uMat m = Jm ε := m.2
  have hKJ : (uMat m⁻¹)ᴴ * Jm ε * uMat m⁻¹ = Jm ε := (m⁻¹).2
  have hJM := jm_swap hKJ hKM
  have hJK := jm_swap hMJ hMK
  have he0 := col_ne_zero hP p
  obtain ⟨μ, hμ⟩ := first_flag_space_one_dimensional hW h hj he he0 (hmF _ _ he).1
  obtain ⟨ν, hν⟩ := first_flag_space_one_dimensional hW h hj he he0 (hmF _ _ he).2
  obtain ⟨κ, hκ⟩ := first_flag_space_one_dimensional hW h hj he he0 (hkF _ _ he).1
  obtain ⟨ρ, hρ⟩ := first_flag_space_one_dimensional hW h hj he he0 (hkF _ _ he).2
  have hKe' : uMat m⁻¹ *ᵥ (P *ᵥ Pi.single q 1) = ν • (P *ᵥ Pi.single q 1) := by
    have e1 : uMat m⁻¹ *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) =
        Jm ε *ᵥ ((Jm ε * uMat m⁻¹) *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1))) := by
      rw [← mulVec_mulVec, jm_jm_mulVec]
    rw [hc, mulVec_smul, e1, hJK, ← mulVec_mulVec, jm_jm_mulVec, hν, mulVec_smul, smul_comm]
  have hMe' : uMat m *ᵥ (P *ᵥ Pi.single q 1) = ρ • (P *ᵥ Pi.single q 1) := by
    have e1 : uMat m *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) =
        Jm ε *ᵥ ((Jm ε * uMat m) *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1))) := by
      rw [← mulVec_mulVec, jm_jm_mulVec]
    rw [hc, mulVec_smul, e1, hJM, ← mulVec_mulVec, jm_jm_mulVec, hρ, mulVec_smul, smul_comm]
  have hμν : μ = star ν := by
    have h1 := bJ_transfer hJM (P *ᵥ Pi.single q 1) (P *ᵥ Pi.single p 1)
    rw [hμ, hKe', bJ_smul_right, bJ_smul_left, bJ_qp hP hpq hG] at h1
    simpa using h1
  have hρκ : ρ = star κ := by
    have h1 := bJ_transfer hJM (P *ᵥ Pi.single p 1) (P *ᵥ Pi.single q 1)
    rw [hMe', hκ, bJ_smul_right, bJ_smul_left, bJ_pq hP hpq hG] at h1
    simpa using h1
  refine Subtype.ext (Units.ext ?_)
  show uMat g * uMat m = uMat m * uMat g
  refine mat_ext fun y => ?_
  have e1 : (uMat g * uMat m) *ᵥ y = uMat g *ᵥ (uMat m *ᵥ y) := by rw [mulVec_mulVec]
  have e2 : (uMat m * uMat g) *ᵥ y = uMat m *ᵥ (uMat g *ᵥ y) := by rw [mulVec_mulVec]
  rw [e1, e2, hg, act hP hpq hG d hd, act hP hpq hG d hd, hdp, hdq, bJ_transfer hJM, bJ_transfer hJM,
    hKe', hκ, bJ_smul_left, bJ_smul_left]
  simp only [mulVec_add, mulVec_smul, hμ, hMe', hμν, hρκ]
  module
end
end GlobalTheory.SplitTorus
end
end
section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem conj_mul_conj {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (d d' : Fin n → ℂ)
    (hdd : ∀ a, d a * d' a = 1) : (P * diagonal d * P⁻¹) * (P * diagonal d' * P⁻¹) = 1 := by
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP)
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P ((isUnit_iff_isUnit_det P).1 hP)
  have h1 : diagonal d * diagonal d' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; exact hdd a
  calc _ = P * (diagonal d * (P⁻¹ * P) * diagonal d') * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hPiP, Matrix.mul_one, h1, Matrix.mul_one, hPPi]
end GlobalTheory.SplitTorus
end
end
section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem keep {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
    {c : ℂ} (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d d' : Fin n → ℂ) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1) (hd' : ∀ a, a ≠ p → a ≠ q → d' a = 1)
    (hdd : ∀ a, d a * d' a = 1) (M : Matrix (Fin n) (Fin n) ℂ) (hMd : M = P * diagonal d * P⁻¹)
    (hM : Mᴴ * Jm ε * M = Jm ε) (y : Fin n → ℂ) (hy : bJ ε (P *ᵥ Pi.single p 1) y = 0) :
    (∃ s : ℂ, M *ᵥ y = y + s • (P *ᵥ Pi.single p 1)) ∧
      ∃ s : ℂ, Mᴴ *ᵥ y = y + s • (P *ᵥ Pi.single p 1) := by
  constructor
  · exact ⟨_, by rw [hMd, act hP hpq hG d hd y, hy, mul_zero, zero_smul, add_zero]⟩
  · have hMN : M * (P * diagonal d' * P⁻¹) = 1 := hMd ▸ conj_mul_conj hP d d' hdd
    refine ⟨((d' q - 1) * bJ ε (P *ᵥ Pi.single p 1) (Jm ε *ᵥ y)) * c, ?_⟩
    rw [conjT_eq hM hMN, ← mulVec_mulVec, ← mulVec_mulVec, act hP hpq hG d' hd' (Jm ε *ᵥ y), hc,
      bJ_twist, hy, mul_zero, mul_zero, zero_smul, add_zero, mulVec_add, mulVec_smul, mulVec_smul,
      jm_jm_mulVec, jm_jm_mulVec, smul_smul]
end GlobalTheory.SplitTorus
end
end
section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem circle_part {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (h : 0 < a) (hW : IsIsoFlag ε j W)
    (hj : j ⟨0, h⟩ = 1) {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (he : P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩) {c : ℂ}
    (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) (θ : ℝ) :
    expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ ∈ KG ε ⊓ leviOne ε W ∧
      ∀ m ∈ leviOne ε W, expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ * m =
        m * expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ := by
  have hT := lie_algebra_split_torus_generator hP hpq hG
  have hg : uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ) =
      P * diagonal (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a))
        * P⁻¹ := toM_expG_conj hP _ hT θ
  have hgJ := (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ).2
  change (uMat _)ᴴ * Jm ε * uMat _ = Jm ε at hgJ
  have hdp : (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) p =
      Complex.exp (θ * Complex.I) := by simp [Pi.single_apply, hpq]
  have hdq : (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) q =
      Complex.exp (θ * Complex.I) := by simp [Pi.single_apply, hpq.symm]
  have hd : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hd' : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (-(θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a))) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hdd : ∀ a, (fun a => Complex.exp (θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a)) a *
      (fun a => Complex.exp (-(θ * (Pi.single p Complex.I + Pi.single q Complex.I : Fin n → ℂ) a))) a = 1 := by
    intro a; simp only; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcomm := comm_J hP hpq hG hc _ _ hdp hdq hd
  rw [← hg] at hcomm
  have hunit : (uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ))ᴴ *
      uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ) = 1 := by
    set M := uMat (expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ)
    calc Mᴴ * M = Mᴴ * (Jm ε * Jm ε) * M := by rw [jm_mul_self, Matrix.mul_one]
      _ = Mᴴ * Jm ε * (Jm ε * M) := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * Jm ε * M * Jm ε := by rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hgJ, jm_mul_self]
  have hflag := mem_flagM' hW h he _ (fun y hy => keep hP hpq hG hc _ _ hd hd' hdd _ hg hgJ y hy)
  refine ⟨Subgroup.mem_inf.2 ⟨?_, ?_⟩, fun m hm => central hP hpq hG h hW hj he hc _ _ hdp hdq hd _ hg m hm⟩
  · show toM _ ∈ Kset ε
    exact ⟨Matrix.mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose]; exact hunit), hcomm⟩
  · exact ⟨hflag, fun i => GlobalTheory.IwDelta.detOn_eq_one ⟨hunit, hflag⟩ i⟩
end GlobalTheory.SplitTorus
end
end
section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
namespace GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem split_part {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (h : 0 < a) (hW : IsIsoFlag ε j W)
    (hj : j ⟨0, h⟩ = 1) {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (he : P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩) {c : ℂ}
    (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) (x : ℝ) :
    IsSplit ε W (Pi.single ⟨0, h⟩ x) (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x) := by
  have hH := lie_H hP hpq hG
  have hg : uMat (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x) =
      P * diagonal (fun a => Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a)) * P⁻¹ :=
    toM_expG_conj hP _ hH x
  have hgJ := (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x).2
  change (uMat _)ᴴ * Jm ε * uMat _ = Jm ε at hgJ
  have hd : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a)) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hd' : ∀ a, a ≠ p → a ≠ q →
      (fun a => Complex.exp (-(x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a))) a = 1 := by
    intro a hap haq; simp [Pi.single_apply, hap, haq]
  have hdd : ∀ a, (fun a => Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a)) a *
      (fun a => Complex.exp (-(x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) a))) a = 1 := by
    intro a; simp only; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hk := fun y hy => keep hP hpq hG hc _ _ hd hd' hdd _ hg hgJ y hy
  have hel : P *ᵥ Pi.single p 1 ∈ W (Fin.last a) := hW.2.1 (Fin.le_last _) he
  refine ⟨mem_flagM' hW h he _ hk, ?_, ?_⟩
  · intro i y hy
    by_cases hi : i = ⟨0, h⟩
    · subst hi
      obtain ⟨t, rfl⟩ := first_flag_space_one_dimensional hW h hj he (col_ne_zero hP p) hy
      rw [Pi.single_eq_same, mulVec_smul, hg, act_col hP]
      have h1 : Complex.exp (x * (Pi.single p 1 - Pi.single q 1 : Fin n → ℂ) p) =
          ((Real.exp x : ℝ) : ℂ) := by simp [Pi.single_apply, hpq, Complex.ofReal_exp]
      rw [h1, smul_comm, sub_self]
      exact zero_mem _
    · rw [Pi.single_eq_of_ne hi, Real.exp_zero, Complex.ofReal_one, one_smul]
      have hb : bJ ε (P *ᵥ Pi.single p 1) y = 0 :=
        hW.2.2.2 _ hel y (hW.2.1 (Fin.le_last _) hy)
      obtain ⟨s, hs⟩ := (hk y hb).1
      rw [hs, add_sub_cancel_left]
      have hle : (⟨1, Nat.succ_lt_succ h⟩ : Fin (a + 1)) ≤ i.castSucc :=
        Fin.le_def.2 (by rw [Fin.coe_castSucc]; exact Nat.one_le_iff_ne_zero.2 (fun h0 => hi (Fin.ext h0)))
      exact Submodule.smul_mem _ s (hW.2.1 hle he)
  · intro y hy
    obtain ⟨s, hs⟩ := (hk y (hy _ hel)).1
    rw [hs, add_sub_cancel_left]
    exact Submodule.smul_mem _ s hel
end GlobalTheory.SplitTorus
end
end
section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
theorem GlobalTheory.SplitTorus.split_torus_circle : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Flag n a) (h : 0 < a), IsIsoFlag ε j W → j ⟨0, h⟩ = 1 → ∀ (P : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) (c : ℂ), IsUnit P → p ≠ q → P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩ → P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) → (∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) → (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) → P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹ ∈ lieSet ε ∧ (∀ x : ℝ, IsSplit ε W (Pi.single ⟨0, h⟩ x) (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x)) ∧ P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹ ∈ lieSet ε ∧ ∀ θ : ℝ, expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ ∈ KG ε ⊓ leviOne ε W ∧ ∀ m ∈ leviOne ε W, expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ * m = m * expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ := by
  intro n ε a j W h hW hj P p q c hP hpq he hc hG
  exact ⟨GlobalTheory.SplitTorus.lie_H hP hpq hG, GlobalTheory.SplitTorus.split_part h hW hj hP hpq he hc hG,
    GlobalTheory.SplitTorus.lie_algebra_split_torus_generator hP hpq hG, fun θ => GlobalTheory.SplitTorus.circle_part h hW hj hP hpq he hc hG θ⟩
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Flag n a) (h : 0 < a), IsIsoFlag ε j W → j ⟨0, h⟩ = 1 → ∀ (P : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) (c : ℂ), IsUnit P → p ≠ q → P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩ → P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) → (∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) → (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0) → P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹ ∈ lieSet ε ∧ (∀ x : ℝ, IsSplit ε W (Pi.single ⟨0, h⟩ x) (expG ε (P * diagonal (Pi.single p 1 - Pi.single q 1) * P⁻¹) x)) ∧ P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹ ∈ lieSet ε ∧ ∀ θ : ℝ, expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ ∈ KG ε ⊓ leviOne ε W ∧ ∀ m ∈ leviOne ε W, expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ * m = m * expG ε (P * diagonal (Pi.single p Complex.I + Pi.single q Complex.I) * P⁻¹) θ := by
  first | exact @GlobalTheory.SplitTorus.split_torus_circle | exact GlobalTheory.SplitTorus.split_torus_circle | (intros; apply GlobalTheory.SplitTorus.split_torus_circle <;> assumption)
