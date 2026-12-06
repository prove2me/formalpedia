-- Prove2me | solution 1 for GlobalTheory.T.unitary_factor_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:52:09.418907+00:00
-- url     : https://prove2.me/submissions/2e06915d-f6b0-4f96-91d9-db57b8785aa3

import Mathlib
import Definitions.hex_aa.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorKernel
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorKernelStatement
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_44.hex_36.Thm_GlobalTheory_IntertwiningDense_IsIntegral_transl
import Theorems.hex_70.hex_54.Thm_GlobalTheory_IntertwiningDense_exists_ne_zero_K
import Theorems.hex_d5.hex_4e.Thm_GlobalTheory_IntertwiningDense_inG_of_exp_mem
import Theorems.hex_f7.hex_f1.Thm_GlobalTheory_IntertwiningDense_isKFinFun_transl
import Theorems.hex_21.hex_e8.Thm_GlobalTheory_IntertwiningDense_isKFinIn_one
import Theorems.hex_df.hex_ee.Thm_GlobalTheory_IntertwiningDense_one_mem_flagN
import Theorems.hex_3f.hex_27.Thm_GlobalTheory_IsoTorus_tor_one
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_IsoTorus_tor_symm
import Theorems.hex_42.hex_54.Thm_GlobalTheory_IsoTorus_tor_tor
import Theorems.hex_35.hex_0f.Thm_GlobalTheory_Published_Langlands_exists_isHaarSub_nbar
import Theorems.hex_27.hex_2a.Thm_GlobalTheory_RealInd_leviOne_opp
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
import Theorems.hex_96.hex_48.Thm_GlobalTheory_RealIwasawa_exists_uMat
import Theorems.hex_be.hex_85.Thm_GlobalTheory_RealIwasawa_finrank_map_toLin
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_RealIwasawa_uMat_mul_inv
import Theorems.hex_fb.hex_9b.Thm_GlobalTheory_T_induced_k_finite_restriction
import Theorems.hex_14.hex_2f.Thm_GlobalTheory_T_intertwiner_of_k_finite_vectors
import Theorems.hex_8d.hex_d2.Thm_GlobalTheory_T_irreducible_K_stable_finite_subspace
import Theorems.hex_6d.hex_37.Thm_GlobalTheory_T_k_finite_orthogonal_complement
import Theorems.hex_6a.hex_0a.Thm_GlobalTheory_T_smooth_intertwiner_extension
import Theorems.hex_59.hex_5f.Thm_GlobalTheory_UnitaryBound_isKFinFun_mul
import Theorems.hex_e4.hex_c4.Thm_P2M_GlobalTheory_IntertwiningDense___injective_9b30423dd83d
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
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Opposite
variable {j : Fin a → ℕ} {W : Flag n a}
end Opposite
end GlobalTheory.RealInd
end
end
section
open Matrix Finset
noncomputable section
namespace GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
section Main
variable {n : ℕ}
end Main
end GlobalTheory.RealIwasawa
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
open Matrix Finset
noncomputable section
namespace GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
section Mat
variable {n : ℕ}
end Mat
end GlobalTheory.RealIwasawa
end
end
section
open Matrix Finset
noncomputable section
namespace GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
section Main
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {a : ℕ} {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
end Main
end GlobalTheory.RealIwasawa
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
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.REAL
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
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.induced_intertwining_integral_nonzero : GlobalTheory.Published.HarishChandraAnalyticity → GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (I : IndModule ε), I.Positive → ∀ ν : Measure (UJ ε), IsHaarSub I.Nbar ν → ∀ v : I.V, v ≠ 0 → ∃ f ∈ I.fns, IsKFinFun f ∧ ∃ h ∈ I.oppFns, I.IsIntegral ν f h ∧ ⟪v, h 1⟫_ℂ ≠ 0 := by
  first | exact @GlobalTheory.IntertwiningDense.intertwining_values_dense | exact GlobalTheory.IntertwiningDense.intertwining_values_dense | (intros; apply GlobalTheory.IntertwiningDense.intertwining_values_dense <;> assumption)
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open Filter Topology
namespace GlobalTheory.UnitaryBound
theorem inner_ι {n : ℕ} {ε : Fin n → Bool} (I : IndModule ε) (f g : I.fns) :
    ⟪I.ι g, I.ι f⟫_ℂ = ∫ k : KG ε, ⟪g.1 k, f.1 k⟫_ℂ ∂muK ε := by
  have hcont : ∀ u : I.fns, Continuous fun k : KG ε => u.1 k := fun u =>
    (mem_indFun_top.1 u.2).1.comp continuous_subtype_val
  have int : ∀ u : I.fns, Integrable (fun k : KG ε => ((‖u.1 k‖ : ℂ)) ^ 2) (muK ε) := fun u =>
    ((Complex.continuous_ofReal.comp (hcont u).norm).pow 2).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have key : ∀ u : I.fns, ((‖I.ι u‖ : ℂ)) ^ 2 = ∫ k : KG ε, ((‖u.1 k‖ : ℂ)) ^ 2 ∂muK ε := fun u => by
    have := I.model.norm_sq u
    rw [← Complex.ofReal_pow, this, ← integral_complex_ofReal]
    push_cast; rfl
  have key' : ∀ u : I.fns, (RCLike.ofReal ‖I.ι u‖ : ℂ) ^ 2 = ∫ k : KG ε, ((‖u.1 k‖ : ℂ)) ^ 2 ∂muK ε := key
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ), ← map_add, ← map_sub, ← map_smul, ← map_sub, ← map_add,
    key', key', key', key']
  have e : (fun k : KG ε => ⟪g.1 k, f.1 k⟫_ℂ) = fun k : KG ε =>
      (((‖(g + f).1 k‖ : ℂ)) ^ 2 - ((‖(g - f).1 k‖ : ℂ)) ^ 2 +
        (((‖(g - (RCLike.I : ℂ) • f).1 k‖ : ℂ)) ^ 2 - ((‖(g + (RCLike.I : ℂ) • f).1 k‖ : ℂ)) ^ 2) * RCLike.I) / 4 := by
    funext k
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
    rfl
  rw [e, integral_div]
  congr 1
  have i12 : Integrable (fun k : KG ε => ((‖(g + f).1 k‖ : ℂ)) ^ 2 - ((‖(g - f).1 k‖ : ℂ)) ^ 2) (muK ε) :=
    (int _).sub (int _)
  have i34 : Integrable (fun k : KG ε => (((‖(g - (RCLike.I : ℂ) • f).1 k‖ : ℂ)) ^ 2 -
      ((‖(g + (RCLike.I : ℂ) • f).1 k‖ : ℂ)) ^ 2) * RCLike.I) (muK ε) := ((int _).sub (int _)).mul_const _
  rw [integral_add i12 i34, integral_sub (int _) (int _), integral_mul_const, integral_sub (int _) (int _)]
end GlobalTheory.UnitaryBound
end
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open Filter Topology
namespace GlobalTheory.UnitaryBound
theorem re_le_of_chamber {n a : ℕ} (j : Fin a → ℕ) (hj : ∀ i, 1 ≤ j i) (s : Fin a → ℂ) (h : 0 < a)
    (hx : ∀ x : Fin a → ℝ, InChamber x → 0 ≤ (pairing j (rho n j - s) x).re) :
    (s ⟨0, h⟩).re ≤ (n : ℝ) - 1 := by
  set i0 : Fin a := ⟨0, h⟩ with hi0
  have hre : ∀ x : Fin a → ℝ, (pairing j (rho n j - s) x).re =
      ∑ i, (j i : ℝ) * ((rho n j i).re - (s i).re) * x i := by
    intro x; simp [pairing, Complex.re_sum, Complex.mul_re]
  have hI : Finset.Iio i0 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun l hl => by simp [hi0, Fin.lt_def] at hl
  have hrho : (rho n j i0).re = n - j i0 := by simp [rho, hI]
  set A := (j i0 : ℝ) * ((rho n j i0).re - (s i0).re) with hA
  set B := ∑ i, (j i : ℝ) * ((rho n j i).re - (s i).re) * ((a : ℝ) - ((i : ℕ) : ℝ)) with hB
  have key : ∀ δ : ℝ, 0 < δ → 0 ≤ A + δ * B := by
    intro δ hδ
    have hc : InChamber (fun i : Fin a => (if i = i0 then (1 : ℝ) else 0) + δ * ((a : ℝ) - ((i : ℕ) : ℝ))) := by
      refine ⟨fun i l hil => ?_, fun i => ?_⟩
      · have hl : l ≠ i0 := fun e => by
          have : (i : ℕ) < l := hil
          rw [e] at this; simp [hi0] at this
        have hil' : ((i : ℕ) : ℝ) < ((l : ℕ) : ℝ) := by exact_mod_cast hil
        simp only [hl, if_false]
        have : (0 : ℝ) ≤ if i = i0 then 1 else 0 := by split_ifs <;> norm_num
        nlinarith
      · have : ((i : ℕ) : ℝ) < a := by exact_mod_cast i.2
        have : (0 : ℝ) ≤ if i = i0 then 1 else 0 := by split_ifs <;> norm_num
        nlinarith
    have := hx _ hc
    rw [hre] at this
    convert this using 1
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, hA, hB, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hA0 : 0 ≤ A := by
    have ht : Tendsto (fun δ : ℝ => A + δ * B) (𝓝[>] 0) (𝓝 (A + 0 * B)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
    simpa using this
  have hj0 : (1 : ℝ) ≤ j i0 := by exact_mod_cast hj i0
  rw [hA, hrho] at hA0
  have : 0 ≤ (n : ℝ) - j i0 - (s i0).re := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  linarith
end GlobalTheory.UnitaryBound
end
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open Filter Topology
namespace GlobalTheory.UnitaryBound
theorem re_nonneg_of_tendsto {p L : ℂ} {F : ℝ → ℂ} {B : ℝ} (hB : ∀ r, ‖F r‖ ≤ B) (hL : L ≠ 0)
    (hF : Tendsto (fun r : ℝ => Complex.exp (r * p) * F r) atTop (𝓝 L)) : 0 ≤ p.re := by
  by_contra hp
  push_neg at hp
  have h0 : Tendsto (fun r : ℝ => Complex.exp (r * p) * F r) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r : ℝ => Real.exp (r * p.re) * B) (fun r => ?_) ?_
    · rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (hB r) (Real.exp_pos _).le
    · have : Tendsto (fun r : ℝ => r * p.re) atTop atBot := tendsto_id.atTop_mul_const_of_neg hp
      simpa using (Real.tendsto_exp_atBot.comp this).mul_const B
  exact hL (tendsto_nhds_unique hF h0)
end GlobalTheory.UnitaryBound
end
end
section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open Filter Topology
namespace GlobalTheory.UnitaryBound
theorem unitary_bound : GlobalTheory.Published.HarishChandraAnalyticity → GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε π → IsURepOn (UJset ε) π → ∀ I : IndModule ε, I.Positive → ∀ Z, IsFactor ε I.ρ Z (kFinVec ε I.ρ) π → (∀ ν : Measure (UJ ε), IsHaarSub I.Nbar ν → (Z : Set I.H) = I.intKer ν) → ∀ h : 0 < I.a, (I.s ⟨0, h⟩).re ≤ (n : ℝ) - 1 := by
  intro hHC hL n ε V _ _ _ π hπ hπu I hI Z hZ hZker h0
  have hL' := hL
  obtain ⟨hInd, hQuot, -, hLim, -⟩ := hL'
  obtain ⟨hadm, -, hgk, hkfin, -, -⟩ := hInd n ε I
  obtain ⟨ν, hν⟩ := GlobalTheory.Published.Langlands.exists_isHaarSub_nbar I.toDatum
  obtain ⟨hZgk, -, -, T, hTY, hTker, hTK, hTX⟩ := hZ
  have hZne : Z ≠ kFinVec ε I.ρ := by
    obtain ⟨-, -, Z', hZ', -, hne, -⟩ := hQuot n ε I hI ν hν
    have : Z = Z' := SetLike.coe_injective ((hZker ν hν).trans hZ'.symm)
    rw [this]; exact hne
  obtain ⟨a₀, ha₀, ha₀K, ha₀Z⟩ := GlobalTheory.T.k_finite_orthogonal_complement n ε I.H I.ρ hadm Z (fun v hv => hZgk.kFin v hv)
    hZgk.kStable hZne
  obtain ⟨φ₀, hφ₀K, rfl⟩ := (hkfin a₀).1 ha₀K
  have hφ₀ : φ₀.1 ≠ 0 := fun e => ha₀ (by rw [show φ₀ = 0 from Subtype.ext e, map_zero])
  obtain ⟨k, hk, hφk⟩ := (GlobalTheory.T.induced_k_finite_restriction n ε I.toDatum φ₀.1 φ₀.2 hφ₀K).2.2 hφ₀
  set φ : I.fns := ⟨fun g => φ₀.1 (g * k), indFun_mul_right φ₀.2 trivial⟩ with hφdef
  have hφK : IsKFinFun φ.1 := isKFinFun_mul hφ₀K hk
  have hφ1 : φ.1 1 ≠ 0 := by simpa [hφdef] using hφk
  have haρ : I.ι φ = I.ρ (uMat k) (I.ι φ₀) := (I.model.transl k trivial φ₀ φ fun g => rfl).symm
  have haK : IsKFin ε I.ρ (I.ι φ) := (hkfin _).2 ⟨φ, hφK, rfl⟩

  have hiso : ∀ v w : I.H, ⟪I.ρ (uMat k) v, I.ρ (uMat k) w⟫_ℂ = ⟪v, w⟫_ℂ := fun v w =>
    (⟨(I.ρ (uMat k)).toLinearMap, fun v => hadm.2.2.1 _ hk v⟩ : I.H →ₗᵢ[ℂ] I.H).inner_map_map v w
  have hinv : ∀ z, I.ρ (uMat k) (I.ρ (uMat k⁻¹) z) = z := fun z => by
    rw [← ContinuousLinearMap.comp_apply, ← hadm.1.2 _ k.2 _ k⁻¹.2, RealIwasawa.uMat_mul_inv, hadm.1.1]; rfl
  have haZ : ∀ z ∈ Z, ⟪I.ι φ, z⟫_ℂ = 0 := fun z hz => by
    rw [haρ, ← hinv z, hiso]
    exact ha₀Z _ (hZgk.kStable _ (inv_mem hk) z hz)

  obtain ⟨w, hwK, hw⟩ := (GlobalTheory.T.intertwiner_of_k_finite_vectors n ε I.H I.ρ V π hadm hπ.2.1 T hTY (fun k hk y hy => hTK k hk y hy)).1
    (I.ι φ) haK fun y hy hTy => haZ y ((hTker y hy).1 hTy)
  have hTfin : ∀ y, IsKFin ε I.ρ y → IsKFin ε π (T y) := fun y hy => by
    have : T y ∈ (kFinVec ε I.ρ).map T := Submodule.mem_map_of_mem hy
    rw [hTY] at this; exact this
  have hcoef := GlobalTheory.T.smooth_intertwiner_extension hHC n ε I.H I.ρ V π hadm hπ.2.1 hgk
    (fun v hv => (GlobalTheory.T.irreducible_K_stable_finite_subspace n ε V π hπu hπ.2.2).2 v hv) T hTfin (fun k hk y hy => hTK k hk y hy)
    (fun X hX y hy => hTX X hX y hy) (I.ι φ) w haK hwK hw

  obtain ⟨f, hf, hfK, hh, -, hint, hne⟩ := GlobalTheory.T.induced_intertwining_integral_nonzero hHC hL n ε I hI ν hν (φ.1 1) hφ1
  obtain ⟨⟨f', hf', hf'K, hf'φ⟩, hφM, -⟩ := GlobalTheory.T.induced_k_finite_restriction n ε I.toDatum φ.1 φ.2 hφK
  obtain ⟨c, hc, -, hlim⟩ := hLim n ε I.toDatum hI ν hν
  have hf'1 : f' 1 = φ.1 1 := hf'φ 1 (one_mem _)
  have hL0 : (c : ℂ) * ∫ u, ⟪f' 1, f u⟫_ℂ ∂ν ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hc.ne') ?_
    have := (hint 1 (φ.1 1) hφM).2
    simp only [mul_one] at this
    rw [hf'1, ← this]; exact hne
  have hιf : IsKFin ε I.ρ (I.ι ⟨f, hf⟩) := (hkfin _).2 ⟨⟨f, hf⟩, hfK, rfl⟩
  refine re_le_of_chamber I.j I.pos I.s h0 fun x hx => ?_
  choose t ht using fun r : ℝ => exists_isSplit I.flag (r • x)
  refine re_nonneg_of_tendsto (B := ‖w‖ * ‖T (I.ι ⟨f, hf⟩)‖) (fun r => ?_) hL0
    ((hlim f hf hfK f' hf' hf'K x hx t fun r => (ht r).1).2)
  have e1 : ∫ k : KG ε, ⟪f' k, f (k * t r)⟫_ℂ ∂muK ε = ⟪I.ι φ, I.ρ (uMat (t r)) (I.ι ⟨f, hf⟩)⟫_ℂ := by
    rw [I.model.transl (t r) trivial ⟨f, hf⟩ ⟨_, indFun_mul_right hf trivial⟩ fun g => rfl, inner_ι]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    rw [hf'φ k k.2]
  rw [e1, hcoef _ hιf _ (t r).2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hπu.2.1 _ (t r).2]
end GlobalTheory.UnitaryBound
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
theorem solution : GlobalTheory.Published.HarishChandraAnalyticity → GlobalTheory.Published.LanglandsClassification → ∀ (n : ℕ) (ε : Fin n → Bool) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsIrrAdm ε π → IsURepOn (UJset ε) π → ∀ I : IndModule ε, I.Positive → ∀ Z, IsFactor ε I.ρ Z (kFinVec ε I.ρ) π → (∀ ν : Measure (UJ ε), IsHaarSub I.Nbar ν → (Z : Set I.H) = I.intKer ν) → ∀ h : 0 < I.a, (I.s ⟨0, h⟩).re ≤ (n : ℝ) - 1 := by
  first | exact @GlobalTheory.UnitaryBound.unitary_bound | exact GlobalTheory.UnitaryBound.unitary_bound | (intros; apply GlobalTheory.UnitaryBound.unitary_bound <;> assumption)
