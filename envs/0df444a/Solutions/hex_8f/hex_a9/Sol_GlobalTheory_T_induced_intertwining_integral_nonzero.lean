-- Prove2me | solution 1 for GlobalTheory.T.induced_intertwining_integral_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:51.233276+00:00
-- url     : https://prove2.me/submissions/96ee911e-ad7c-4866-b2a3-21e6361d2fd4

import Mathlib
import Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzero
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_cf.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzeroStatement
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Theorems.hex_44.hex_36.Thm_GlobalTheory_IntertwiningDense_IsIntegral_transl
import Theorems.hex_70.hex_54.Thm_GlobalTheory_IntertwiningDense_exists_ne_zero_K
import Theorems.hex_d5.hex_4e.Thm_GlobalTheory_IntertwiningDense_inG_of_exp_mem
import Theorems.hex_f7.hex_f1.Thm_GlobalTheory_IntertwiningDense_isKFinFun_transl
import Theorems.hex_21.hex_e8.Thm_GlobalTheory_IntertwiningDense_isKFinIn_one
import Theorems.hex_df.hex_ee.Thm_GlobalTheory_IntertwiningDense_one_mem_flagN
import Theorems.hex_27.hex_2a.Thm_GlobalTheory_RealInd_leviOne_opp
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
import Theorems.hex_e4.hex_c4.Thm_P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Induced
variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Induced
end GlobalTheory.RealInd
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
end Structure
end GlobalTheory.RealInd
end
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.IntertwiningDense
variable {n : ℕ} {ε : Fin n → Bool}
theorem intertwining_values_dense : GlobalTheory.Published.HarishChandraAnalyticity → GlobalTheory.Published.LanglandsClassification →
    ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε), I.Positive → ∀ ν : Measure (UJ ε), IsHaarSub I.Nbar ν →
      ∀ v : I.V, v ≠ 0 → ∃ f ∈ I.fns, IsKFinFun f ∧ ∃ h ∈ I.oppFns, I.IsIntegral ν f h ∧ ⟪v, h 1⟫_ℂ ≠ 0 := by
  intro hHC hLC n ε I hpos ν hν v hv
  obtain ⟨hInd, hQuot, -⟩ := hLC
  obtain ⟨-, -, hgk, hiff, hder, -⟩ := hInd n ε I
  obtain ⟨hex, hrd, Z, hZ, hZgk, hZne, -, -⟩ := hQuot n ε I hpos ν hν
  have hS0 : valSpace I ν ≠ ⊥ := by
    obtain ⟨w, hw, hwZ⟩ : ∃ w ∈ kFinVec ε I.ρ, w ∉ Z := by
      by_contra hcon
      push_neg at hcon
      exact hZne (le_antisymm (fun w hw => hZgk.kFin w hw) hcon)
    obtain ⟨f, hfk, rfl⟩ := (hiff w).1 hw
    obtain ⟨h, hh, hhk, hi⟩ := hex f.1 f.2 hfk
    have hne : h ≠ 0 := by
      rintro rfl
      apply hwZ
      have : I.ι f ∈ (Z : Set I.H) := by rw [hZ]; exact ⟨f, hfk, rfl, hi⟩
      exact this
    obtain ⟨k, hk, hhk0⟩ := exists_ne_zero_K hh hhk hne
    intro hbot
    have hmem : h k ∈ valSpace I ν := ⟨fun g => f.1 (g * k), indFun_mul_right f.2 trivial,
      isKFinFun_transl hfk hk, fun g => h (g * k), indFun_mul_right hh trivial, isKFinFun_transl hhk hk,
      IsIntegral.transl hi k, by simp⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hhk0 hmem
  have hlie : ∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ t : ℝ, NormedSpace.exp (t • X) ∈ mats (leviOne ε I.W)) →
      ∀ w ∈ valSpace I ν, ∃ w' ∈ valSpace I ν,
        HasDerivAt (fun t : ℝ => I.σ (NormedSpace.exp (t • X)) w) w' 0 := by
    rintro X hX _ ⟨f, hf, hfk, h, hh, hhk, hi, rfl⟩
    have hXg : X ∈ lieSet ε := inG_of_exp_mem fun t => by
      obtain ⟨y, -, hy⟩ := hX t
      rw [← hy]
      exact y.2
    obtain ⟨f', hrf, hdf⟩ := hder ⟨f, hf⟩ hfk X hXg
    have hf'k : IsKFinFun f'.1 := by
      have h1 : IsKFin ε I.ρ (I.ι ⟨f, hf⟩) := (hiff _).2 ⟨⟨f, hf⟩, hfk, rfl⟩
      have h2 : IsKFin ε I.ρ (I.ι f') := by rw [← hdf]; exact hgk.lieStable X hXg _ h1
      obtain ⟨f'', hk'', he⟩ := (hiff _).1 h2
      rwa [ι_injective I he] at hk''
    obtain ⟨h', hh', hh'k, hi'⟩ := hex f'.1 f'.2 hf'k
    have hrh := hrd f hf hfk X hXg f'.1 h h' hrf hi hi'
    refine ⟨h' 1, ⟨f'.1, f'.2, hf'k, h', hh', hh'k, hi', rfl⟩, ?_⟩
    have e : (fun t : ℝ => h (1 * expG ε X t)) = fun t : ℝ => I.σ (NormedSpace.exp (t • X)) (h 1) := by
      funext t
      obtain ⟨y, hy, hyX⟩ := hX t
      have hyt : expG ε X t = y := by
        apply Subtype.ext
        apply Units.ext
        have := toM_expG ε X t hXg
        rw [Complex.coe_smul] at this
        exact this.trans hyX.symm
      rw [one_mul, hyt, ← hyX]
      have hy' : y ∈ leviOne ε (opp ε I.W) := by rw [leviOne_opp]; exact hy
      have := (mem_indFun_top.1 hh).2 1 (one_mem_flagN _) y hy' 0 1 isSplit_one 1
      simpa [pairing] using this
    have := hrh 1
    rwa [e] at this
  have hd := hHC.2 n ε I.a I.j I.W I.flag I.pos I.V I.σ I.temp.2.2.1 I.temp.2.1 (valSpace I ν) hS0
    (fun w ⟨f, hf, hfk, h, hh, hhk, hi, hw⟩ => hw ▸ isKFinIn_one hh hhk) hlie
  by_contra hcon
  push_neg at hcon
  have hz : ((valSpace I ν : Submodule ℂ I.V) : Set I.V) ⊆ {w | ⟪v, w⟫_ℂ = 0} :=
    fun w ⟨f, hf, hfk, h, hh, hhk, hi, hw⟩ => hw ▸ hcon f hf hfk h hh hi
  have hcl : IsClosed {w : I.V | ⟪v, w⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have : ⟪v, v⟫_ℂ = 0 := closure_minimal hz hcl (hd v)
  exact hv (inner_self_eq_zero.1 this)
end GlobalTheory.IntertwiningDense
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
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.HarishChandraAnalyticity → GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε), I.Positive → ∀ ν : Measure (UJ ε), IsHaarSub I.Nbar ν → ∀ v : I.V, v ≠ 0 → ∃ f ∈ I.fns, IsKFinFun f ∧ ∃ h ∈ I.oppFns, I.IsIntegral ν f h ∧ ⟪v, h 1⟫_ℂ ≠ 0 := by
  first | exact @GlobalTheory.IntertwiningDense.intertwining_values_dense | exact GlobalTheory.IntertwiningDense.intertwining_values_dense | (intros; apply GlobalTheory.IntertwiningDense.intertwining_values_dense <;> assumption)
