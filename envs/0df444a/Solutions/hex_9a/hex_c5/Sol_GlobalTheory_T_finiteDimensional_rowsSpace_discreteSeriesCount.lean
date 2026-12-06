-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_rowsSpace_discreteSeriesCount
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:16:31.364023+00:00
-- url     : https://prove2.me/submissions/ca4a732f-8771-4e56-80a4-531cab687a28

import Mathlib
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCount
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalRowsSpaceDiscreteSeriesCountStatement
import Theorems.hex_01.hex_af.Thm_GlobalTheory_CountSteps_steps
import Theorems.hex_0b.hex_41.Thm_GlobalTheory_DSId_LowCharGap_lowChar_of_formula
import Theorems.hex_cf.hex_89.Thm_GlobalTheory_DSId_LowCharGap_two_mul_lt_gap
import Theorems.hex_94.hex_e6.Thm_GlobalTheory_Dec_countHyp_isKTypeOf_lowKSub
import Theorems.hex_8f.hex_f5.Thm_GlobalTheory_Dec_countHyp_numerics
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_Dec_locDec_of_decGap
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_DeepCover_unipotent_orbit_cover
import Theorems.hex_10.hex_18.Thm_GlobalTheory_DeepFamilyGap_beP_nonneg
import Theorems.hex_4f.hex_76.Thm_GlobalTheory_DeepFamilyGap_iterate
import Theorems.hex_c9.hex_a9.Thm_GlobalTheory_DeepFamilyGap_mult_le
import Theorems.hex_50.hex_a2.Thm_GlobalTheory_DeepFamilyGap_self_mem_omega
import Theorems.hex_60.hex_a3.Thm_GlobalTheory_EvalBound_exists_contRep_bound_of_isKTypeOf
import Theorems.hex_f3.hex_04.Thm_GlobalTheory_GaugeConst_exists_unique_isGauge
import Theorems.hex_47.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_tens_w_mem
import Theorems.hex_d8.hex_38.Thm_GlobalTheory_IntertwinerFrame_exists_orthonormal_frame_of_le
import Theorems.hex_7b.hex_4f.Thm_GlobalTheory_OmegaLeast_half_truncatedLeastLatticeSize_le_unipotentNeighbourhood
import Theorems.hex_f2.hex_6c.Thm_GlobalTheory_RowsFinMult_bessel
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_RowsFinMult_card_le_of_pointwise
import Theorems.hex_9e.hex_53.Thm_GlobalTheory_RowsFinMult_finiteDimensional_of_bound
import Theorems.hex_70.hex_45.Thm_GlobalTheory_RowsFinMult_half_le_least
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_RowsFinMult_vol_lt_top
import Theorems.hex_31.hex_c9.Thm_GlobalTheory_SobolevBound_gauge_pos
import Theorems.hex_65.hex_e1.Thm_GlobalTheory_SobolevBound_sobolev_bound
import Theorems.hex_c2.hex_20.Thm_GlobalTheory_StepBoundOneRep_stepBound_of_eigen
import Theorems.hex_ac.hex_81.Thm_GlobalTheory_StepGlob_stepBoundAt_of_local
import Theorems.hex_b3.hex_b7.Thm_GlobalTheory_T_exists_continuousRowRepresentatives_lowestKType
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_T_idempotent_intertwiner_images_cuspidal_of_level
import Theorems.hex_83.hex_73.Thm_GlobalTheory_T_lowestKType_compressionFormula_of_strictLowestKType
import Theorems.hex_67.hex_44.Thm_GlobalTheory_T_lowestKType_isKType_of_large_gaps
import Theorems.hex_bb.hex_3c.Thm_GlobalTheory_T_measure_fundamentalDomain_lt_of_deepPoint_bound
import Theorems.hex_56.hex_ce.Thm_GlobalTheory_deep_region_exponents
import Theorems.hex_cc.hex_1a.Thm_P2M_GlobalTheory_DeepFamilyGap_monotone__09503b87a513
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.DSId.LowCharGap
open GlobalTheory.Dec.FormF
variable {n : ℕ}
theorem lowChar : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsHCParam lam → IsDS ε lam σ → ∀ h : ℝ, GapAtLeast ε lam h → 120 * (n : ℝ) * ((rkR ε : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h → ∀ s ∈ lowKSub ε lam σ, ∀ y : H, IsZEigen ε (fun a => (lam a : ℂ)) (fun g => ⟪y, σ g s⟫_ℂ) := fun n ε lam H _ _ σ hlam hσ h hgap hh =>
  lowChar_of_formula GlobalTheory.T.lowestKType_compressionFormula_of_strictLowestKType n ε lam H σ hlam hσ h hgap hh
    (GlobalTheory.T.lowestKType_isKType_of_large_gaps n ε lam H σ hlam hσ (fun a b hab => two_mul_lt_gap hgap hh a b hab))
end GlobalTheory.DSId.LowCharGap
end
end
section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.lowestKType_infinitesimalChar_large_gap : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsHCParam lam → IsDS ε lam σ → ∀ h : ℝ, GapAtLeast ε lam h → 120 * (n : ℝ) * ((rkR ε : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h → ∀ s ∈ lowKSub ε lam σ, ∀ y : H, IsZEigen ε (fun a => (lam a : ℂ)) (fun g => ⟪y, σ g s⟫_ℂ) := by
  first | exact @GlobalTheory.DSId.LowCharGap.lowChar | exact GlobalTheory.DSId.LowCharGap.lowChar | (intros; apply GlobalTheory.DSId.LowCharGap.lowChar <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.Dec
theorem stepBoundAt_of_countHyp : ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ)
    (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → ∀ P : ℕ, GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.StepBoundAt B b P := by
  intro B Cg n₀ d p q b hn₀ hC
  obtain ⟨-, -, -, -, -, -, hrk, -, -, -, -, -, h, -, hgap, -, -, -, h120, -⟩ :=
    countHyp_numerics B Cg n₀ d p q b hn₀ hC
  have hK := countHyp_isKTypeOf_lowKSub B Cg n₀ d p q b hn₀ hC
  obtain ⟨hD, -, -, -, -, -, -, -, hlam, -⟩ := hC
  refine GlobalTheory.StepGlob.stepBoundAt_of_local B b (fun v => ?_)
  obtain ⟨hpar, hds, -, -⟩ := hD v
  have hU : IsURepOn (UJset (B.I.ε v)) (B.σ v) := hds.2.2.1
  have h120v : 120 * (B.I.n : ℝ) * ((rkR (B.I.ε v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by
    rw [hrk v]; exact h120
  have heig := GlobalTheory.T.lowestKType_infinitesimalChar_large_gap B.I.n (B.I.ε v) (B.lam v) (B.H v) (B.σ v) hpar hds h (hgap v) h120v
  exact ⟨hU, GlobalTheory.StepBoundOneRep.stepBound_of_eigen B.I.n (B.I.ε v) (B.H v) (B.σ v) (B.lam v) b hU
    (hK v) heig (hlam v)⟩
end GlobalTheory.Dec
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.discreteSeries_stepBound_of_countingHypotheses : ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → ∀ P : ℕ, GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.StepBoundAt B b P := by
  first | exact @GlobalTheory.Dec.stepBoundAt_of_countHyp | exact GlobalTheory.Dec.stepBoundAt_of_countHyp | (intros; apply GlobalTheory.Dec.stepBoundAt_of_countHyp <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.DeepFamilyGap
theorem deep_bound_family : ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ) (c : InfinitePlace B.I.F → ℝ) (x : B.I.GA) (D : ℕ) (T : Fin D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund)) (Fr : Fin D → B.Hs → B.I.GA → ℂ), 8 ≤ n₀ → 1 ≤ q → CountHyp B Cg n₀ d p q b → (∀ v, IsGauge (B.I.ε v) (c v)) → least B.I x < tauStar B q b → (∀ i, IsReps B (T i) (Fr i)) → (∀ i u, ‖T i u‖ = ‖u‖) → (∀ i u, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T i u))) → ‖vv B Fr (B.tens B.w) x‖ ^ 2 ≤ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x) * Real.sqrt B.I.f * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ (16 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (6 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * Real.exp B.I.f * (17 * Real.sqrt B.I.n / least B.I x ^ 2) ^ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (D : ℝ) * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal := by
  intro B Cg n₀ d p q b c x D T Fr hn₀ hq hCH hc hτ hR hiso hcusp
  obtain ⟨hDS, -, hn₀n, hq2, -, -, hb2, -, -, hg, -⟩ := id hCH
  obtain ⟨-, hrd, hf, -, -, -, hrk, -, -, -, -, htau, -⟩ :=
    GlobalTheory.Dec.countHyp_numerics B Cg n₀ d p q b hn₀ hCH
  obtain ⟨htau2, hb19⟩ := htau hq
  have hn8 : 8 ≤ B.I.n := le_trans hn₀ hn₀n
  have hn1 : 1 ≤ B.I.n := by omega
  have hτpos : 0 < least B.I x :=
    ((GlobalTheory.CountSteps.steps B.I x 1 one_pos).2.2.2.2.2.2.2.2 hn1).1
  have hτhalf : least B.I x < 1 / 2 := lt_trans hτ htau2
  have hτ1 : tau1 B.I x = least B.I x := min_eq_right hτhalf.le
  obtain ⟨W, hW, hcov⟩ := GlobalTheory.DeepCover.unipotent_orbit_cover B.I x B.g q hg hn1
    (fun v => (hrk v).le) hτhalf
  have hτX : least B.I x ≤ ((B.I.n : ℝ) * B.I.f * B.I.rd * B.g * b)⁻¹ ^ (11 * q) := hτ.le
  have hex := GlobalTheory.deep_region_exponents B.I.n B.I.f q B.I.rd B.g b (least B.I x) hn8 hf hq hq2 hrd hb2
    (by exact_mod_cast hg) hτpos hτX
  have hrho : GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x) ≤ Real.log 2 := hex.1
  have hρ0 : 0 ≤ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x) := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh
    have hg0 : (1 : ℝ) ≤ B.g := by exact_mod_cast hg
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.sqrt_nonneg _)) (by linarith)) (by linarith)) (Real.rpow_nonneg (by linarith) _))
      (by norm_num)
  have hS : ∀ P, StepBoundAt B b P := GlobalTheory.T.discreteSeries_stepBound_of_countingHypotheses B Cg n₀ d p q b hn₀ hCH
  have hβ : beP B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + B.I.n ^ 2 * B.I.f) =
      GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) := rfl
  have hβ0 : 0 ≤ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) := by
    rw [← hβ]; exact beP_nonneg _ _ _
  have hβle : beP B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) ≤
      GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) := by
    rw [← hβ]; exact monotone₂ _ _ (Nat.le_add_right _ _)
  have hc0 : 0 < ∏ v, c v := Finset.prod_pos fun v _ => GlobalTheory.SobolevBound.gauge_pos (hc v)
  have hN : B.I.n ^ 2 * B.I.f = GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B := rfl
  have hK0 : 0 ≤ (6 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * Real.exp B.I.f * (17 * Real.sqrt B.I.n / least B.I x ^ 2) ^ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (D : ℝ) * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (Real.exp_pos _).le) (pow_nonneg (by positivity) _)) (Nat.cast_nonneg _)) hc0.le)
      ENNReal.toReal_nonneg
  have h0 : ∀ y ∈ omega B.I x W (GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x)),
      ∀ u ∈ VP B (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B), ‖vv B Fr u y‖ ≤
        Real.sqrt ((6 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * Real.exp B.I.f * (17 * Real.sqrt B.I.n / least B.I x ^ 2) ^ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (D : ℝ) * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal) * ‖u‖ := by
    intro y hy u hu
    have hs := GlobalTheory.SobolevBound.sobolev_bound B b c (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) D T Fr hn8 hg hb19 hc hS
      hR hiso y u hu
    rw [hβ, hN] at hs
    have ht : least B.I x / 2 ≤ tau1 B.I y := by
      rw [← hτ1]; exact GlobalTheory.OmegaLeast.half_truncatedLeastLatticeSize_le_unipotentNeighbourhood B.I x W _ hn1 hrho y hy
    have hm := mult_le (n := (B.I.n : ℝ)) (by exact_mod_cast hn1) hτpos hτhalf ht
    have hle : ‖vv B Fr u y‖ ^ 2 ≤ ((6 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * Real.exp B.I.f * (17 * Real.sqrt B.I.n / least B.I x ^ 2) ^ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (D : ℝ) * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal) * ‖u‖ ^ 2 := by
      refine hs.trans ?_
      gcongr
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK0, Real.sqrt_sq (norm_nonneg _)] at this
  have key := GlobalTheory.DeepFamilyGap.iterate B b (GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x)) _ _
    (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) D T Fr x W hg hW hcov hS hR hcusp hρ0 (Real.sqrt_nonneg _) hβle h0
    (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) 0 (by simp) x (self_mem_omega B.I x W hρ0) (B.tens B.w)
    (GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.tens_w_mem B hDS 0).1
  rw [(GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.tens_w_mem B hDS 0).2, mul_one] at key
  have hA0 : 0 ≤ 2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x) * Real.sqrt B.I.f *
      GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ0) (Real.sqrt_nonneg _)) hβ0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [mul_pow, ← pow_mul, Real.sq_sqrt hK0] at hsq
  refine hsq.trans (le_of_eq ?_)
  rw [show 8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * 2 = 16 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B by ring]
  ring
end GlobalTheory.DeepFamilyGap
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.deepPoint_bound_cuspidalIsometricIntertwinerFamily : ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ) (c : InfinitePlace B.I.F → ℝ) (x : B.I.GA) (D : ℕ) (T : Fin D → (B.Hs →L[ℂ] B.I.L2 B.μf B.fund)) (Fr : Fin D → B.Hs → B.I.GA → ℂ), 8 ≤ n₀ → 1 ≤ q → CountHyp B Cg n₀ d p q b → (∀ v, IsGauge (B.I.ε v) (c v)) → least B.I x < tauStar B q b → (∀ i, IsReps B (T i) (Fr i)) → (∀ i u, ‖T i u‖ = ‖u‖) → (∀ i u, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T i u))) → ‖vv B Fr (B.tens B.w) x‖ ^ 2 ≤ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.radRh B q (least B.I x) * Real.sqrt B.I.f * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ (16 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (6 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.stepBe B.I.n b (8 * q * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B + GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B)) ^ GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B * Real.exp B.I.f * (17 * Real.sqrt B.I.n / least B.I x ^ 2) ^ (2 * GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.dimN B) * (D : ℝ) * (∏ v, c v) / (B.μf (B.I.Kg B.g)).toReal := by
  first | exact @GlobalTheory.DeepFamilyGap.deep_bound_family | exact GlobalTheory.DeepFamilyGap.deep_bound_family | (intros; apply GlobalTheory.DeepFamilyGap.deep_bound_family <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.RowsFinMult
private theorem le_mul_div_of_le_mul_div_of_mul_le (S P Q R Dr V e : ℝ) (hV : 0 < V) (hDr : 0 ≤ Dr)
    (h1 : S ≤ P * Dr * Q / R) (h2 : P * Q / R * V ≤ e) : S ≤ Dr * e / V := by
  have h3 : P * Q / R ≤ e / V := by
    rw [le_div_iff₀ hV]
    exact h2
  calc S ≤ P * Dr * Q / R := h1
    _ = (P * Q / R) * Dr := by ring
    _ ≤ (e / V) * Dr := mul_le_mul_of_nonneg_right h3 hDr
    _ = Dr * e / V := by ring
end GlobalTheory.RowsFinMult
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.RowsFinMult
theorem rows_finiteDimensional : GlobalTheory.DSId.DecGap → GlobalTheory.FlagMeas.AbsoluteVolume → ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) := by
  intro hD hV B Cg n₀ d p q b hn₀ hH
  have hB : IsDSData B d := hH.1
  have hs : SigIs B p q := hH.2.1
  have hqn : q ^ 2 ≤ B.I.n := hH.2.2.2.1
  have hn8 : 8 ≤ B.I.n := le_trans hn₀ hH.2.2.1
  have hg : 1 ≤ B.g := hH.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hrd, hf1, -, -, -, hrk, -, -, -, hts, -, h, -, hgap, hbig40, -, -, h120, -⟩ :=
    GlobalTheory.Dec.countHyp_numerics B Cg n₀ d p q b hn₀ hH
  have hK := GlobalTheory.Dec.countHyp_isKTypeOf_lowKSub B Cg n₀ d p q b hn₀ hH
  have h120' : ∀ v, 120 * (B.I.n : ℝ) * ((rkR (B.I.ε v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h := by
    intro v
    rw [hrk v]
    exact h120
  have hLoc := GlobalTheory.Dec.locDec_of_decGap hD B d h hB hgap h120'
  have hE := GlobalTheory.T.idempotent_intertwiner_images_cuspidal_of_level B d h hB hK hg h120' hLoc hbig40
  obtain ⟨hvpos, hvtop⟩ := vol_lt_top hV B p q hs hqn hn8 hrd
  obtain ⟨C, hC⟩ := GlobalTheory.EvalBound.exists_contRep_bound_of_isKTypeOf B d hB hK (by omega) hg
  have hw1 : ‖B.tens B.w‖ = 1 := by
    have e' : ∀ v, ⟪B.w v, B.w v⟫_ℂ = 1 := fun v => by
      rw [inner_self_eq_norm_sq_to_K, (hB v).2.2.1.1]
      simp
    have e3 : ‖B.tens B.w‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, B.tens_spec.1, Finset.prod_congr rfl (fun v _ => e' v),
        Finset.prod_const_one]
      simp
    have e4 := norm_nonneg (B.tens B.w)
    nlinarith
  choose c hc0 hc hcu using fun v => GlobalTheory.GaugeConst.exists_unique_isGauge B.I.n (B.I.ε v)
  have hVpos : 0 < (B.I.muA B.μf B.fund).toReal := ENNReal.toReal_pos hvpos.ne' hvtop.ne
  set V := (B.I.muA B.μf B.fund).toReal with hVdef
  set m : ℝ := min (1 / 2) (tauStar B q b) with hmdef
  have hm : 0 < m := lt_min (by norm_num) hts
  set M : ℝ := m⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) with hMdef
  set e : ℝ := Real.exp (-((B.I.n : ℝ) ^ 2 * B.I.f)) with hedef
  have he : e ≤ 1 / 2 := by
    have hy1 : (1 : ℝ) ≤ (B.I.n : ℝ) ^ 2 * B.I.f := by
      have a1 : (8 : ℝ) ≤ B.I.n := by exact_mod_cast hn8
      have a2 : (1 : ℝ) ≤ B.I.f := by exact_mod_cast hf1
      nlinarith
    have a3 := Real.add_one_le_exp ((B.I.n : ℝ) ^ 2 * B.I.f)
    have a4 : e * Real.exp ((B.I.n : ℝ) ^ 2 * B.I.f) = 1 := by
      rw [hedef, ← Real.exp_add]
      simp
    have a5 := Real.exp_pos (-((B.I.n : ℝ) ^ 2 * B.I.f))
    rw [← hedef] at a5
    nlinarith
  refine finiteDimensional_of_bound _ (Nat.ceil (2 * (C ^ 2 * M ^ 2) * V)) (fun S hS hSfd => ?_)
  have hSH : S ≤ B.I.HomS B.σs B.μf B.fund B.R := fun A hA => (hE A (hS hA)).1
  obtain ⟨T, hTS, hiso, horth⟩ :=
    GlobalTheory.IntertwinerFrame.exists_orthonormal_frame_of_le B d hB S hSH hSfd
  have hTH : ∀ i, T i ∈ B.I.HomS B.σs B.μf B.fund B.R := fun i => hSH (hTS i)
  have hTk : ∀ i u, ∀ k ∈ B.I.Kg B.g, B.R (1, k) (T i u) = T i u :=
    fun i u => ((hE _ (hS (hTS i))).2 u).2
  have hTc : ∀ i u, B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T i u)) :=
    fun i u => ((hE _ (hS (hTS i))).2 u).1
  choose Fr hFr using fun i => GlobalTheory.T.exists_continuousRowRepresentatives_lowestKType B d hB hK hg (T i) (hTH i) (fun u k hk => hTk i u k hk)
  have hmem : B.tens B.w ∈ GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.VP B 0 := by
    apply Submodule.subset_span
    refine ⟨[], B.w, by simp, fun v => (hB v).2.2.1.2, ?_⟩
    first
    | rfl
    | simp [GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.wordAct]
  have hG : ∀ i, IsContRep B (T i (B.tens B.w)) (Fr i (B.tens B.w)) :=
    fun i => (hFr i 0 _ hmem).1
  have hy : ∀ i, ‖T i (B.tens B.w)‖ = 1 := fun i => by rw [hiso, hw1]
  have hD0 : (0 : ℝ) ≤ (Module.finrank ℂ S) := Nat.cast_nonneg _
  have hpt : ∀ x, ∑ i, ‖Fr i (B.tens B.w) x‖ ^ 2 ≤ (Module.finrank ℂ S) * e / V + C ^ 2 * M ^ 2 := by
    intro x
    have hfirst : 0 ≤ ((Module.finrank ℂ S) : ℝ) * e / V := by positivity
    have hsecond : 0 ≤ C ^ 2 * M ^ 2 := by positivity
    by_cases hx : 1 ≤ q ∧ least B.I x < tauStar B q b
    · have h1 := GlobalTheory.T.deepPoint_bound_cuspidalIsometricIntertwinerFamily B Cg n₀ d p q b c x (Module.finrank ℂ S) T Fr hn₀ hx.1 hH hc hx.2 hFr hiso hTc
      have h2 := (GlobalTheory.T.measure_fundamentalDomain_lt_of_deepPoint_bound hV B Cg n₀ d p q b c x hn₀ hx.1 hH hc hx.2).2
      have hvv : ‖GlobalTheory.Deep.vv B Fr (B.tens B.w) x‖ ^ 2 = ∑ i, ‖Fr i (B.tens B.w) x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [GlobalTheory.Deep.vv]
      rw [hvv] at h1
      have h3 := le_mul_div_of_le_mul_div_of_mul_le _ _ _ _ _ _ _ hVpos hD0 h1 h2
      linarith
    · have htau : m ≤ tau1 B.I x := by
        show m ≤ min (1 / 2) (least B.I x)
        rcases Nat.eq_zero_or_pos q with hq0 | hq1
        · have hl := half_le_least B.I (by omega) (fun v => by rw [hrk v, hq0]) x
          rw [min_eq_left hl]
          exact min_le_left _ _
        · have hle : tauStar B q b ≤ least B.I x := by
            by_contra hlt
            exact hx ⟨hq1, not_le.mp hlt⟩
          exact min_le_min le_rfl hle
      have hb := bessel B C (fun x => (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f)) (B.tens B.w) hw1 hC
        T (fun i => Fr i (B.tens B.w)) hTH (fun i => hTk i _) hiso horth hG x
      have ht0 : 0 ≤ (tau1 B.I x)⁻¹ := inv_nonneg.mpr (le_trans hm.le htau)
      have ht1 : (tau1 B.I x)⁻¹ ≤ m⁻¹ := inv_anti₀ hm htau
      have ht2 : (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) ≤ M := pow_le_pow_left₀ ht0 ht1 _
      have ht3 : 0 ≤ (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) := pow_nonneg ht0 _
      have h4 : (C * (tau1 B.I x)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f)) ^ 2 ≤ C ^ 2 * M ^ 2 := by
        rw [mul_pow]
        gcongr
      linarith
  have hK0 : 0 ≤ ((Module.finrank ℂ S) : ℝ) * e / V + C ^ 2 * M ^ 2 := by positivity
  have hcard := card_le_of_pointwise B hvtop (fun i => T i (B.tens B.w)) (fun i => Fr i (B.tens B.w))
    hy hG _ hK0 hpt
  rw [← hVdef, add_mul, div_mul_cancel₀ _ hVpos.ne'] at hcard
  have hDB : ((Module.finrank ℂ S) : ℝ) ≤ 2 * (C ^ 2 * M ^ 2) * V := by nlinarith
  have hfin : ((Module.finrank ℂ S) : ℝ) ≤ (Nat.ceil (2 * (C ^ 2 * M ^ 2) * V) : ℕ) := le_trans hDB (Nat.le_ceil _)
  exact_mod_cast hfin
end GlobalTheory.RowsFinMult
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.DSId.DecGap → GlobalTheory.FlagMeas.AbsoluteVolume → ∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) := by
  first | exact @GlobalTheory.RowsFinMult.rows_finiteDimensional | exact GlobalTheory.RowsFinMult.rows_finiteDimensional | (intros; apply GlobalTheory.RowsFinMult.rows_finiteDimensional <;> assumption)
