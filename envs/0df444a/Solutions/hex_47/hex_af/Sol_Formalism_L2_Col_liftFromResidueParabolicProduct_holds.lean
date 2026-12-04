-- Prove2me | solution 1 for Formalism.L2.Col.liftFromResidueParabolicProduct_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:12:34.724898+00:00
-- url     : https://prove2.me/submissions/7f3f287d-1d8b-4901-a7f9-ded2e15196cb

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_ce.hex_3c.Thm_Formalism_L2_Col_ob2rMat_mul
import Theorems.hex_7c.hex_bc.Thm_Formalism_L2_Col_ob2rMat_one
import Theorems.hex_cb.hex_42.Thm_Formalism_L2_Col_residueR1_lifts_to_stabilizer
import Theorems.hex_89.hex_b4.Thm_Formalism_L2_Col_allowed_beta_contradiction
import Theorems.hex_15.hex_a5.Thm_Formalism_L2_Col_reducedMatrix_eq_of_isReduction
import Theorems.hex_4a.hex_f2.Thm_Formalism_L2_Col_residueFrameEntry_eq_coord
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_54.hex_96.Thm_Formalism_L2_Col_framePos_lt
import Theorems.hex_98.hex_fa.Thm_Formalism_L2_Col_mem_parahoric_of_blockTriangular
import Theorems.hex_20.hex_8f.Thm_Formalism_L2_Col_ranks_frame_inequalities
import Theorems.hex_e5.hex_f5.Thm_Formalism_L2_Col_reducedMatrix_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Col
theorem _root_.solution (m2 : ℕ) : LiftFromResidueParabolicProduct Ch sel mu cst m2 := by
  intro hB i hi P hP h₀ hh₀ hbar hred hin
  obtain ⟨hk, hr, hrN, -⟩ := ranks_frame_inequalities R hB.hm (show i + 1 ≤ m2 + 1 by omega)
  have hq := ciQ_mem P.1
  have hu := ciQ_notMem_sq hB.hX hB.hPr hP
  have hq0 := ciQ_ne_zero hu
  have hmS : R.m = 2 * R.rS + 2 := by
    unfold Ranks.rS
    obtain ⟨a, ha⟩ := R.m_even
    have := R.two_le_m
    omega
  have hh₀' : h₀ ∈ stabL X.E _ (LocE.lamY P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) fun i => i + 1) := by
    have h := hh₀
    unfold lamYat at h
    rwa [if_pos hP] at h
  obtain ⟨ρ, hρ, κ, hκ, heq⟩ := hin
  obtain ⟨ρ', hρ'R, hρ'S, hρ'M⟩ := residueR1_lifts_to_stabilizer hq0 ρ hρ
  have hM0 : ob2M P.1 (qOf P.1) h₀ = ob2rMat hbar := reducedMatrix_eq_of_isReduction hred
  have hκ'S : ρ'⁻¹ * h₀ ∈ stabL X.E _ (LocE.lamY P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) fun i => i + 1) :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hρ'S) hh₀'
  have hMκ : ob2M P.1 (qOf P.1) (ρ'⁻¹ * h₀) = ob2rMat κ := by
    have h1 : ob2M P.1 (qOf P.1) ρ' * ob2M P.1 (qOf P.1) (ρ'⁻¹ * h₀) = ob2rMat ρ * ob2rMat κ := by
      rw [← reducedMatrix_mul hq0 hρ'S hκ'S, mul_inv_cancel_left, hM0, heq, ob2rMat_mul]
    rw [hρ'M] at h1
    have h2 : ob2rMat ρ⁻¹ * ob2rMat ρ = 1 := by rw [← ob2rMat_mul, inv_mul_cancel, ob2rMat_one]
    calc ob2M P.1 (qOf P.1) (ρ'⁻¹ * h₀) = ob2rMat ρ⁻¹ * (ob2rMat ρ * ob2M P.1 (qOf P.1) (ρ'⁻¹ * h₀)) := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = ob2rMat κ := by rw [h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hJ : ρ'⁻¹ * h₀ ∈ LocE.JGsym P.1 (qOf P.1) R.k R.rS R.r R.t (R.N (i + 1)) (cOf R (i + 1)) := by
    refine mem_parahoric_of_blockTriangular hq hu hk hr (by omega) hκ'S ?_ ?_ ?_
    · intro l l' hlt
      rw [hMκ]
      by_contra hne0
      have hne : LocE.fPos R.k (cOf R (i + 1)) (R.N (i + 1)) l.1 ≠ LocE.fPos R.k (cOf R (i + 1)) (R.N (i + 1)) l'.1 := by
        intro h
        have hlt' : betaExponentOfRanks R.k R.rS R.r R.t (LocE.fPos R.k (cOf R (i + 1)) (R.N (i + 1)) l'.1) <
            betaExponentOfRanks R.k R.rS R.r R.t (LocE.fPos R.k (cOf R (i + 1)) (R.N (i + 1)) l.1) := hlt
        rw [h] at hlt'
        exact lt_irrefl _ hlt'
      have hall := hκ.2 _ _ (framePos_lt hk l.2) (framePos_lt hk l'.2) hne (by rw [@residueFrameEntry_eq_coord _ (resField P.1) _ _ _ hk]; exact hne0)
      exact allowed_beta_contradiction hmS hall hlt
    · intro l hl
      rw [hMκ]
      have h := hκ.1 _ hl
      rwa [@residueFrameEntry_eq_coord _ (resField P.1) _ _ _ hk] at h
    · intro l l' hl hl'
      rw [hMκ]
      by_contra hne0
      have hall := hκ.2 _ _ (framePos_lt hk l.2) (framePos_lt hk l'.2) (by omega) (by rw [@residueFrameEntry_eq_coord _ (resField P.1) _ _ _ hk]; exact hne0)
      rw [hl'] at hall
      unfold ocbAllow at hall
      split_ifs at hall <;> omega
  unfold SameDC
  rw [hB.sharp]
  refine ⟨ρ', hρ'R, ρ'⁻¹ * h₀, ?_, by rw [mul_one, mul_inv_cancel_left]⟩
  unfold Jat
  rw [if_pos hP, if_pos rfl]
  exact hJ
end Formalism.L2.Col
