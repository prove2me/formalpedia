-- Prove2me | solution 1 for GlobalTheory.T.fockActions_isHolomorphicProductKRepFamily
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:12:09.465331+00:00
-- url     : https://prove2.me/submissions/bfaa356d-ad78-4ab2-9bc4-4c6d1e4b12db

import Mathlib
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamilyStatement
import Theorems.hex_55.hex_c2.Thm_GlobalTheory_FockHol_EntryDiff_const
import Theorems.hex_b2.hex_54.Thm_GlobalTheory_FockHol_EntryDiff_inv
import Theorems.hex_30.hex_01.Thm_GlobalTheory_FockHol_EntryDiff_transpose
import Theorems.hex_c4.hex_ce.Thm_GlobalTheory_FockHol_fact_diff
import Theorems.hex_2e.hex_14.Thm_GlobalTheory_FockHol_fockL_aniso
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_FockHol_invT_mem_KC
import Theorems.hex_d1.hex_76.Thm_GlobalTheory_FockHol_isHolFam_of
import Theorems.hex_a2.hex_d0.Thm_GlobalTheory_FockHol_one_mem_KC
import Theorems.hex_e2.hex_be.Thm_GlobalTheory_T_fockPolynomialAction_one_mul_adjoint
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.FockHol
open Matrix
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem main : ∀ (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (x₁ x₂ x₃ : D.what₂.Tau → ℤ),
    IsHolFam ε fockL (factK n ε x₁ x₂ x₃) ∧ IsHolFam (fun _ => allPos n) fockL (factU (n := n) ε x₁ x₂ x₃) := by
  intro D m n ε x₁ x₂ x₃
  obtain ⟨h1, hm, ha⟩ := GlobalTheory.T.fockPolynomialAction_one_mul_adjoint D m n ε x₁ x₂ x₃
  have hU : ∀ τ, IsUnit ((1 : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) τ) := fun _ => isUnit_one
  have hK : ∀ τ, (1 : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) τ ∈ GlobalTheory.Dec.KC (ε τ) := fun _ => one_mem_KC
  constructor
  · refine isHolFam_of fockL_aniso ?_ (fun a b ha' hb => ?_) (fun a ha' x y => ?_) (fun a z hz da x y => ?_)
    · rw [← h1, factK]
      congr 1
      funext τ
      simp
    · rw [factK, factK, factK, ← hm _ _ _ _ (fun τ => invT_mem_KC (ha' τ)) (fun τ => invT_mem_KC (hb τ)) hU hU,
        mul_one]
      congr 1
      funext τ
      simp [Matrix.mul_inv_rev]
    · rw [factK, factK, ha _ _ (fun τ => invT_mem_KC (ha' τ)) hU]
      have e1 : (fun τ => (((a τ)⁻¹)ᵀ)ᴴ) = fun τ => (((a τ)ᴴ)⁻¹)ᵀ := by
        funext τ
        rw [← Matrix.conjTranspose_nonsing_inv]
        ext i j
        simp
      have e2 : (fun τ => ((1 : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) τ)ᴴ) = 1 := by
        funext τ
        simp
      rw [e1, e2]
    · exact fact_diff ε x₁ x₂ x₃ (k := fun w τ => ((a w τ)⁻¹)ᵀ) (u := fun _ => 1)
        (fun τ => invT_mem_KC (hz τ)) hU (fun τ => ((da τ).inv (hz τ).1).transpose)
        (fun τ => EntryDiff.const _) x y
  · refine isHolFam_of fockL_aniso h1 (fun a b ha' hb => ?_) (fun a ha' x y => ?_) (fun a z hz da x y => ?_)
    · rw [factU, factU, factU, ← hm _ _ _ _ hK hK (fun τ => (ha' τ).1) (fun τ => (hb τ).1), mul_one]
    · rw [factU, factU, ha _ _ hK (fun τ => (ha' τ).1)]
      have e2 : (fun τ => ((1 : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) τ)ᴴ) = 1 := by
        funext τ
        simp
      rw [e2]
    · exact fact_diff ε x₁ x₂ x₃ (k := fun _ => 1) (u := a) hK (fun τ => (hz τ).1)
        (fun τ => EntryDiff.const _) da x y
end GlobalTheory.FockHol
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (x₁ x₂ x₃ : D.what₂.Tau → ℤ), IsHolFam ε fockL (factK n ε x₁ x₂ x₃) ∧ IsHolFam (fun _ => allPos n) fockL (factU (n := n) ε x₁ x₂ x₃) := by
  first | exact @GlobalTheory.FockHol.main | exact GlobalTheory.FockHol.main | (intros; apply GlobalTheory.FockHol.main <;> assumption)
