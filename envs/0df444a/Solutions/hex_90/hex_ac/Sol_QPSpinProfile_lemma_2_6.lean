-- Prove2me | solution 1 for QPSpinProfile.lemma_2_6
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:32:21.421458+00:00
-- url     : https://prove2.me/submissions/d42b1c11-ba65-412f-b949-889d09892370

import Mathlib
import Definitions.hex_e7.hex_54.Def_QPSpinProfile_PauliString
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_9f.hex_3c.Def_QPSpinProfile_Hhit
import Definitions.hex_f9.hex_1f.Def_QPSpinProfile_coverNum
import Definitions.hex_6b.hex_67.Def_HighDimProb_Concentration_SubgaussianNorm_v2
import Definitions.hex_28.hex_74.Def_HighDimProb_Chaining_CoveringNumber
import Definitions.hex_78.hex_6f.Def_HighDimProb_Chaining_ProcessESup
import Definitions.hex_74.hex_a8.Def_GaussianMatrix_basic

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Pauli

open Matrix QPSpinProfile

end QPSpinProfile.Dev.Pauli
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Gauss

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {ι : Type} [Fintype ι]

noncomputable abbrev γ (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

/-- the linear Gaussian functional -/
noncomputable def lin (t : EuclideanSpace ℝ ι) (g : ι → ℝ) : ℝ := ∑ i, t i * g i

theorem lin_eq_inner (t : EuclideanSpace ℝ ι) (g : ι → ℝ) : lin t g = ⟪t, WithLp.toLp 2 g⟫ := by
  rw [PiLp.inner_apply]
  unfold lin
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem lin_sub (t s : EuclideanSpace ℝ ι) (g : ι → ℝ) : lin t g - lin s g = lin (t - s) g := by
  simp only [lin_eq_inner, inner_sub_left]

theorem map_lin (t : EuclideanSpace ℝ ι) :
    (γ ι).map (lin t) = gaussianReal 0 (‖t‖ ^ 2).toNNReal := by
  have h1 : lin t = (innerSL ℝ t) ∘ (WithLp.toLp 2) := by
    funext g
    simp [lin_eq_inner]
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), γ, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]

theorem lin_meas (t : EuclideanSpace ℝ ι) : Measurable (lin t) := by
  unfold lin
  fun_prop

theorem lin_integrable (t : EuclideanSpace ℝ ι) : Integrable (lin t) (γ ι) := by
  have h : Integrable (id : ℝ → ℝ) ((γ ι).map (lin t)) := by
    rw [map_lin]
    exact (memLp_id_gaussianReal 1).integrable (by simp)
  exact h.comp_measurable (lin_meas t)

theorem lin_mean (t : EuclideanSpace ℝ ι) : ∫ g, lin t g ∂(γ ι) = 0 := by
  have h := integral_map (μ := γ ι) (φ := lin t) (f := fun x : ℝ => x) (lin_meas t).aemeasurable
    aestronglyMeasurable_id
  rw [← h, map_lin, integral_id_gaussianReal]

end QPSpinProfile.Dev.Gauss
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Energy

open Matrix MeasureTheory QPSpinProfile
open QPSpinProfile.Dev.Pauli QPSpinProfile.Dev.Gauss
open scoped ComplexOrder

variable (n p : ℕ)

noncomputable def cst : ℝ := (Real.sqrt (n.choose p : ℝ))⁻¹

/-- embed a profile-like function into Euclidean space with the canonical norm -/
noncomputable def emb (f : PauliString n p → ℝ) : EuclideanSpace ℝ (PauliString n p) :=
  WithLp.toLp 2 (fun P => cst n p * f P)

noncomputable def av (ρ : Matrix (Qubits n) (Qubits n) ℂ) : EuclideanSpace ℝ (PauliString n p) :=
  emb n p (profile p ρ)

theorem emb_apply (f : PauliString n p → ℝ) (P : PauliString n p) :
    emb n p f P = cst n p * f P := rfl

theorem energy_eq (ρ : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    energy ρ g = lin (av n p ρ) g := by
  unfold energy hamiltonian lin av
  rw [Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, emb_apply]
  unfold profile cst
  ring

end QPSpinProfile.Dev.Energy
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Neg26

open Matrix MeasureTheory ProbabilityTheory QPSpinProfile
open QPSpinProfile.Dev.Gauss QPSpinProfile.Dev.Energy
open scoped ENNReal ComplexOrder

def x0 : Qubits 3 := ![0, 0, 0]
def x1 : Qubits 3 := ![0, 0, 1]

def st (x : Qubits 3) : Matrix (Qubits 3) (Qubits 3) ℂ := Matrix.single x x 1

theorem st_density (x : Qubits 3) : WildeQIT.IsDensityOperator (st x) := by
  constructor
  · have : st x = diagonal (Pi.single x (1 : ℂ)) := by
      unfold st
      rw [diagonal_single]
    rw [this]
    refine PosSemidef.diagonal fun i => ?_
    rw [Pi.zero_apply, Pi.single_apply]
    split_ifs <;> simp
  · simp [st]

theorem prof (x : Qubits 3) (P : PauliString 3 2) :
    profile 2 (st x) P = (∏ i, pauliMat (P.1 i) (x i) (x i)).re := by
  unfold profile st
  rw [trace_mul_single]
  simp [PauliString.mat]

def J0 : Finset (Fin 3) := {0, 1}

theorem agree : coordProj J0 (profile 2 (st x0) - profile 2 (st x1)) = (0 : PauliString 3 2 → ℝ) := by
  funext P
  unfold coordProj
  rw [Pi.zero_apply]
  split_ifs with h
  · have h2 : P.1 2 = 0 := by
      by_contra hc
      have : (2 : Fin 3) ∈ J0 := h (by simp [PauliString.supp, hc])
      exact absurd this (by decide)
    have e0 : x1 0 = x0 0 := rfl
    have e1 : x1 1 = x0 1 := rfl
    rw [Pi.sub_apply, prof, prof, Fin.prod_univ_three, Fin.prod_univ_three, h2, e0, e1]
    have : pauliMat 0 (x0 2) (x0 2) = pauliMat 0 (x1 2) (x1 2) := by
      simp [pauliMat]
    rw [this, sub_self]
  · rfl

def P0 : PauliString 3 2 := ⟨![3, 0, 3], by decide⟩

theorem differ : av 3 2 (st x0) - av 3 2 (st x1) ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (PauliString 3 2) => v P0) h
  have a : profile 2 (st x0) P0 = 1 := by
    rw [prof, Fin.prod_univ_three]
    simp [P0, x0, pauliMat]
  have b : profile 2 (st x1) P0 = -1 := by
    rw [prof, Fin.prod_univ_three]
    simp [P0, x1, pauliMat]
  have c : cst 3 2 ≠ 0 := by
    unfold cst
    have : (0 : ℝ) < (Nat.choose 3 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by norm_num : 2 ≤ 3)
    positivity
  simp only [PiLp.sub_apply, PiLp.zero_apply, av, emb_apply, a, b] at h1
  apply c
  linarith

theorem delta_eq (g : PauliString 3 2 → ℝ) :
    deltaRef 3 2 {st x0} {st x1} g = max (lin (av 3 2 (st x0) - av 3 2 (st x1)) g) 0 := by
  unfold deltaRef maxEnergy
  rw [Set.image_singleton, Set.image_singleton, csSup_singleton, csSup_singleton, energy_eq,
    energy_eq, lin_sub]

theorem lhs_pos :
    (∫⁻ g, ENNReal.ofReal (deltaRef 3 2 {st x0} {st x1} g) ∂(gaussMeasure 3 2)) ≠ 0 := by
  intro h
  set w := av 3 2 (st x0) - av 3 2 (st x1) with hw
  have hμ : gaussMeasure 3 2 = γ (PauliString 3 2) := rfl
  simp only [delta_eq, ← hw, hμ] at h
  have h1 : (fun g => ENNReal.ofReal (max (lin w g) 0)) =ᵐ[γ (PauliString 3 2)] 0 :=
    (lintegral_eq_zero_iff ((lin_meas w).max measurable_const).ennreal_ofReal).1 h
  have h2 : ∀ᵐ g ∂(γ (PauliString 3 2)), 0 ≤ -lin w g := by
    filter_upwards [h1] with g hg
    have : max (lin w g) 0 ≤ 0 := ENNReal.ofReal_eq_zero.1 hg
    have := (le_max_left (lin w g) 0).trans this
    linarith
  have h3 : ∫ g, -lin w g ∂(γ (PauliString 3 2)) = 0 := by
    rw [integral_neg, lin_mean, neg_zero]
  have h4 := (integral_eq_zero_iff_of_nonneg_ae h2 (lin_integrable w).neg).1 h3
  have h5 : lin w =ᵐ[γ (PauliString 3 2)] fun _ => (0 : ℝ) := by
    filter_upwards [h4] with g hg
    simpa using hg
  have h6 : (γ (PauliString 3 2)).map (lin w) = (γ (PauliString 3 2)).map (fun _ => (0 : ℝ)) :=
    Measure.map_congr h5
  rw [map_lin, Measure.map_const, measure_univ, one_smul] at h6
  have hv : (‖w‖ ^ 2).toNNReal ≠ 0 := by
    have : 0 < ‖w‖ := norm_pos_iff.2 differ
    exact (Real.toNNReal_pos.2 (by positivity)).ne'
  haveI := noAtoms_gaussianReal (μ := 0) hv
  have h7 := congrArg (fun ν : Measure ℝ => ν {0}) h6
  simp at h7

theorem cover_one (ε : ℝ) (hε : 0 < ε) :
    coverNum ε (profileClass 3 2 {st x0}) = 1 := by
  apply le_antisymm
  · unfold coverNum
    refine iInf_le_of_le {profile 2 (st x0)} (iInf_le_of_le ?_ (by simp))
    unfold profileClass
    rw [Set.image_singleton, Set.singleton_subset_iff]
    simp [profileNorm, hε.le]
  · unfold coverNum
    refine le_iInf fun s => le_iInf fun hs => ?_
    have := hs (Set.mem_image_of_mem _ (Set.mem_singleton (st x0)))
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, _⟩ := this
    exact_mod_cast Finset.card_pos.2 ⟨c, hc⟩

end QPSpinProfile.Dev.Neg26

namespace QPSpinProfile

open MeasureTheory

theorem chk_lemma_2_6_neg : ¬ ( ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ) (Cn Bn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (r : ℝ),
      2 ≤ p → p ≤ n → m ≤ n - p → 0 < r →
      Cn.Nonempty → (∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ) →
      Bn.Nonempty → (∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ) →
      (∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r) →
      (∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
          ≤ ENNReal.ofReal C *
              ∫⁻ ε in Set.Ioc 0 (2 * r),
                (if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
                  ENNReal.ofReal (Real.sqrt (Real.log
                    (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ)))))
            + ENNReal.ofReal (C * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m))) ∧
      Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | (∫ g', deltaRef n p Cn Bn g' ∂(gaussMeasure n p)) + t ≤ deltaRef n p Cn Bn g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p)))) := by
  rintro ⟨C, hC, h⟩
  set c : ENNReal := ENNReal.ofReal (Real.sqrt (Real.log (2 * ((admissible 3 1).card : ℝ) * 1)))
    + ENNReal.ofReal (C * Real.sqrt 3 ^ 2 * Real.sqrt (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) with hc
  set L := ∫⁻ g, ENNReal.ofReal (deltaRef 3 2 {Dev.Neg26.st Dev.Neg26.x0}
    {Dev.Neg26.st Dev.Neg26.x1} g) ∂(gaussMeasure 3 2) with hL
  have key : ∀ r : ℝ, 0 < r → L ≤ ENNReal.ofReal C * (c * ENNReal.ofReal (2 * r)) := by
    intro r hr
    have H := (h 3 2 1 {Dev.Neg26.st Dev.Neg26.x0} {Dev.Neg26.st Dev.Neg26.x1} r le_rfl (by norm_num)
      (by norm_num) hr (Set.singleton_nonempty _)
      (fun ρ hρ => by rw [Set.mem_singleton_iff] at hρ; rw [hρ]; exact Dev.Neg26.st_density _)
      (Set.singleton_nonempty _)
      (fun ρ hρ => by rw [Set.mem_singleton_iff] at hρ; rw [hρ]; exact Dev.Neg26.st_density _)
      (fun ρ hρ => by
        rw [Set.mem_singleton_iff] at hρ
        refine ⟨Dev.Neg26.J0, ?_, Dev.Neg26.st Dev.Neg26.x1,
          subset_convexHull ℝ _ (Set.mem_singleton _), ?_⟩
        · unfold admissible
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by decide⟩
        · rw [hρ, Dev.Neg26.agree]
          simp [profileNorm, hr.le])).1
    refine H.trans (mul_le_mul' le_rfl (le_of_eq ?_))
    have e : ∫⁻ _ε in Set.Ioc (0 : ℝ) (2 * r), c = c * ENNReal.ofReal (2 * r) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [← e]
    refine setLIntegral_congr_fun measurableSet_Ioc fun ε hε => ?_
    simp only [Dev.Neg26.cover_one ε hε.1, ENat.one_ne_top, if_false, ENat.toNat_one,
      Nat.cast_one, hc]
  have hctop : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hctop ENNReal.ofReal_ne_top))
    (key 1 one_pos)
  have hLpos : 0 < L.toReal := ENNReal.toReal_pos Dev.Neg26.lhs_pos hLtop
  set K := C * c.toReal with hK
  have hK0 : 0 ≤ K := mul_nonneg hC.le ENNReal.toReal_nonneg
  have hr : 0 < L.toReal / (4 * (K + 1)) := div_pos hLpos (by positivity)
  have h1 := key _ hr
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hctop ENNReal.ofReal_ne_top)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_ofReal (by positivity), ← mul_assoc, ← hK] at h2
  have h3 : K * (2 * (L.toReal / (4 * (K + 1)))) < L.toReal := by
    have e : K * (2 * (L.toReal / (4 * (K + 1)))) = L.toReal * (K / (2 * (K + 1))) := by
      field_simp
      ring
    rw [e]
    have : K / (2 * (K + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc L.toReal * (K / (2 * (K + 1))) < L.toReal * 1 := mul_lt_mul_of_pos_left this hLpos
      _ = _ := mul_one _
  linarith

end QPSpinProfile
end

open MeasureTheory Filter Topology QPSpinProfile in
theorem solution : ¬ ( ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ) (Cn Bn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (r : ℝ),
      2 ≤ p → p ≤ n → m ≤ n - p → 0 < r →
      Cn.Nonempty → (∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ) →
      Bn.Nonempty → (∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ) →
      (∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r) →
      (∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
          ≤ ENNReal.ofReal C *
              ∫⁻ ε in Set.Ioc 0 (2 * r),
                (if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
                  ENNReal.ofReal (Real.sqrt (Real.log
                    (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ)))))
            + ENNReal.ofReal (C * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m))) ∧
      Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | (∫ g', deltaRef n p Cn Bn g' ∂(gaussMeasure n p)) + t ≤ deltaRef n p Cn Bn g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p)))) := @QPSpinProfile.chk_lemma_2_6_neg
