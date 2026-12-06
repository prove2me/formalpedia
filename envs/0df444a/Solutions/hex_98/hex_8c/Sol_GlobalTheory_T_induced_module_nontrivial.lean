-- Prove2me | solution 1 for GlobalTheory.T.induced_module_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:29.137637+00:00
-- url     : https://prove2.me/submissions/81d7b736-1028-41d5-8480-0506ddc8dbdb

import Mathlib
import Definitions.hex_da.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivial
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_82.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivialStatement
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_FlagLeviGroup_continuous_uMat
import Theorems.hex_83.hex_12.Thm_GlobalTheory_IndNonzero_continuous_apply_of_isURepOn
import Theorems.hex_f5.hex_9e.Thm_GlobalTheory_IndNonzero_mem_leviOne_of_mem_parab_KG
import Theorems.hex_ba.hex_e9.Thm_GlobalTheory_RealInd_exists_spherical
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_RealIwasawa_exists_stab_mul_compact
import Theorems.hex_be.hex_ca.Thm_GlobalTheory_T_continuous_of_iwasawa_continuous
import Theorems.hex_ff.hex_c3.Thm_GlobalTheory_T_continuous_section_levi_equivariant
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_T_induced_function_l2_positive
import Theorems.hex_3a.hex_98.Thm_GlobalTheory_T_parabolic_projection_to_levi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.FlagLeviGroup
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.FlagLeviGroup
end
end
section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Structure
variable {j : Fin a → ℕ} {W : Flag n a}
variable (ε)
end Structure
end GlobalTheory.RealInd
end
end
section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Structure
variable {j : Fin a → ℕ} {W : Flag n a}
end Structure
end GlobalTheory.RealInd
end
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
namespace GlobalTheory.IndNonzero
theorem exists_equivariant {n : ℕ} {ε : Fin n → Bool} (D : Datum ε) :
    ∃ F : UJ ε → D.V, Continuous F ∧ F 1 ≠ 0 ∧ ∀ u ∈ flagN ε D.W, ∀ m ∈ leviOne ε D.W, ∀ x t,
      IsSplit ε D.W x t → ∀ g, F (u * m * t * g) = D.σ (uMat m) (F g) := by
  classical
  obtain ⟨hU, -⟩ := D.temp.2.2
  have hW := D.flag
  have hj := D.pos
  obtain ⟨φ, hφc, hφ1, hφm⟩ := GlobalTheory.T.continuous_section_levi_equivariant n ε D
  obtain ⟨μ, hμc, hμM, hμmul, hμs⟩ := GlobalTheory.T.parabolic_projection_to_levi n D.a ε D.j D.W hW hj
  have hPK := fun p hp hk => mem_leviOne_of_mem_parab_KG hW hj (p := p) hp hk
  have hσmul : ∀ m ∈ leviOne ε D.W, ∀ m' ∈ leviOne ε D.W, ∀ w,
      D.σ (uMat (m * m')) w = D.σ (uMat m) (D.σ (uMat m') w) := by
    intro m hm m' hm' w
    rw [uMat_mul, hU.1.2 _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩]
    rfl
  have h1N : (1 : UJ ε) ∈ flagN ε D.W := ⟨fun i y _ => by simp [uMat_one], fun y _ => by simp [uMat_one]⟩
  have hμid : ∀ m ∈ leviOne ε D.W, μ m = m := fun m hm => by
    simpa using (hμs 1 h1N m hm 0 1 isSplit_one).2
  have dec : ∀ g : UJ ε, ∃ p ∈ parab ε D.W, ∃ k ∈ KG ε, g = p * k := fun g => by
    obtain ⟨k, hk, hp⟩ := GlobalTheory.RealIwasawa.exists_stab_mul_compact hW g
    refine ⟨g * k⁻¹, hp, k, ?_, by group⟩
    rw [← SetLike.mem_coe, KG_eq]
    exact hk
  have wd : ∀ p ∈ parab ε D.W, ∀ k ∈ KG ε, ∀ p' ∈ parab ε D.W, ∀ k' ∈ KG ε, p * k = p' * k' →
      D.σ (uMat (μ p)) (φ k) = D.σ (uMat (μ p')) (φ k') := by
    intro p hp k hk p' hp' k' hk' e
    have hck : p'⁻¹ * p = k' * k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have hcP : p'⁻¹ * p ∈ parab ε D.W := mul_mem (inv_mem hp') hp
    have hcK : p'⁻¹ * p ∈ KG ε := hck ▸ mul_mem hk' (inv_mem hk)
    have hcM := hPK _ hcP hcK
    have h1 : μ p = μ p' * (p'⁻¹ * p) := by
      conv_lhs => rw [show p = p' * (p'⁻¹ * p) by group]
      rw [hμmul p' hp' _ hcP, hμid _ hcM]
    have h2 : φ k' = D.σ (uMat (p'⁻¹ * p)) (φ k) := by
      rw [← hφm _ hcM hcK, hck, inv_mul_cancel_right]
    rw [h1, hσmul _ (hμM p' hp') _ hcM, h2]
  choose pp hpp kk hkk hpk using dec
  let F : UJ ε → D.V := fun g => D.σ (uMat (μ (pp g))) (φ (kk g))
  have hF : ∀ p ∈ parab ε D.W, ∀ k ∈ KG ε, F (p * k) = D.σ (uMat (μ p)) (φ k) := fun p hp k hk =>
    wd _ (hpp _) _ (hkk _) p hp k hk (hpk (p * k)).symm
  have hFc : Continuous F := by
    refine GlobalTheory.T.continuous_of_iwasawa_continuous n D.a ε D.j D.W hW D.V F ?_
    have : (fun q : parab ε D.W × KG ε => F ((q.1 : UJ ε) * (q.2 : UJ ε))) =
        fun q => D.σ (uMat (μ q.1)) (φ q.2) := funext fun q => hF _ q.1.2 _ q.2.2
    rw [this]
    refine continuous_apply_of_isURepOn hU (mf := fun q : parab ε D.W × KG ε => uMat (μ q.1)) (wf := fun q => φ q.2) ?_ ?_ ?_
    · exact continuous_uMat.comp ((hμc.comp_continuous continuous_subtype_val fun p => p.2).comp continuous_fst)
    · exact fun q => ⟨μ q.1, hμM _ q.1.2, rfl⟩
    · exact hφc.comp (continuous_subtype_val.comp continuous_snd)
  refine ⟨F, hFc, ?_, fun u hu m hm x t ht g => ?_⟩
  · have := hF 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    rw [this, hμid 1 (one_mem _), uMat_one, hU.1.1, ContinuousLinearMap.one_apply]
    exact hφ1
  · obtain ⟨hP, hμ⟩ := hμs u hu m hm x t ht
    have e : u * m * t * pp g * kk g = u * m * t * g := by rw [mul_assoc (u * m * t), ← hpk g]
    rw [← e, hF _ (mul_mem hP (hpp g)) _ (hkk g), hμmul _ hP _ (hpp g), hμ, hσmul _ hm _ (hμM _ (hpp g))]
end GlobalTheory.IndNonzero
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open scoped InnerProductSpace
namespace GlobalTheory.IndNonzero
theorem indModule_nontrivial : ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε), Nontrivial I.H := by
  intro n ε I
  obtain ⟨F, hFc, hF1, hFl⟩ := exists_equivariant I.toDatum
  obtain ⟨e, he, he1, -⟩ := exists_spherical I.flag I.pos I.s
  have hf : (fun g => e g • F g) ∈ I.fns := by
    rw [mem_indFun_top]
    refine ⟨(mem_indFun_top.1 he).1.smul hFc, fun u hu m hm x t ht g => ?_⟩
    have := (mem_indFun_top.1 he).2 u hu m hm x t ht g
    simp only [ContinuousLinearMap.one_apply, smul_eq_mul] at this
    rw [this, hFl u hu m hm x t ht g, map_smul, smul_smul]
  have hpos := GlobalTheory.T.induced_function_l2_positive n ε I.toDatum _ hf 1 (by simpa [he1] using hF1)
  have hι : I.ι ⟨_, hf⟩ ≠ 0 := by
    intro h0
    have := I.model.norm_sq ⟨_, hf⟩
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    exact hpos.ne this
  exact nontrivial_of_ne _ _ hι
end GlobalTheory.IndNonzero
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε), Nontrivial I.H := by
  first | exact @GlobalTheory.IndNonzero.indModule_nontrivial | exact GlobalTheory.IndNonzero.indModule_nontrivial | (intros; apply GlobalTheory.IndNonzero.indModule_nontrivial <;> assumption)
