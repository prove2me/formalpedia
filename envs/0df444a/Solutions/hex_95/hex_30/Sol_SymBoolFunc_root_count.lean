-- Prove2me | solution 1 for SymBoolFunc.root_count
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:05:14.0497+00:00
-- url     : https://prove2.me/submissions/691d9402-432e-40ea-8563-b367c73ab2ee

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Theorems.hex_6b.hex_8a.Thm_SymBoolFunc_count_le_inner_add_removed
import Theorems.hex_69.hex_4a.Thm_SymBoolFunc_defect_angle_range
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison
import Theorems.hex_99.hex_50.Thm_SymBoolFunc_far_sector
import Theorems.hex_02.hex_e3.Thm_SymBoolFunc_filtered_defect_heights_prime
import Theorems.hex_a4.hex_16.Thm_SymBoolFunc_hankel_count_constant
import Theorems.hex_69.hex_5b.Thm_SymBoolFunc_inner_count_le
import Theorems.hex_21.hex_c3.Thm_SymBoolFunc_short_annihilator
import Theorems.hex_a8.hex_a2.Thm_SymBoolFunc_standing_bounds

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

theorem sum_le_tsum {α ι : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
    [TopologicalSpace α] [SupConvergenceClass α] [IsOrderedAddMonoid α] [OrderClosedTopology α]
    {f : ι → α} (s : Finset ι) : ∑ x ∈ s, f x ≤ ∑' x, f x :=
  Summable.sum_le_tsum s (fun _ _ ↦ zero_le)
    ⟨_, tendsto_atTop_iSup fun _ _ ↦ Finset.sum_le_sum_of_subset⟩

end

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem WorkingBlock.ranges_of_scale {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C)
    (hM : 2 ≤ scaleM Λs n) (hR : 0 < scaleR Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n)
    (h2 : (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n)
    (hr : (deficitScale Λs n : ℝ) = scaleM Λs n * scaleR Λs n) :
    1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  set M := (scaleM Λs n : ℝ) with hMdef
  set R := scaleR Λs n
  have hMR : (2 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hu0 : 0 < uZero Λs n := by unfold uZero; positivity
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) < M ^ 3 * R := by positivity
    linarith
  have hlong := W.long
  have hw : (W.u : ℝ) = W.w * uZero Λs n := by
    rw [WorkingBlock.w]; field_simp
  have hw1 : 1 ≤ W.w := by
    rw [WorkingBlock.w, le_div_iff₀ hu0]
    have : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hwpos : 0 < W.w := by linarith
  have hu0e : uZero Λs n = cOne * M ^ 2 * R := rfl
  refine ⟨hw1, ?_, ?_, ?_, ?_⟩
  · rw [WorkingBlock.bigS, hw, hu0e, hr, le_div_iff₀ hn]
    have : 0 ≤ cOne ^ 2 * W.w ^ 2 * M ^ 4 * R ^ 2 / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R / 4)]
  · rw [WorkingBlock.bigS, hw, hu0e, hr, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ cOne * W.w)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ hn (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne * W.w)]

/-- Equation `eq:agreement-parameter-ranges`, with `w ≥ 1`. -/
theorem agreement_parameter_ranges :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C),
      1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λs hΛ
  filter_upwards [eventually_scale_comparison hΛ] with n hsc
  obtain ⟨hM2, h1, h2, hΛlo, _, hreq⟩ := hsc
  intro S C W
  have hℓ1 := ellOf_gt_one n
  have hRe : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hR : 0 < scaleR Λs n := by rw [hRe]; nlinarith
  apply W.ranges_of_scale hM2 hR h1 h2
  rw [hreq, hRe]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

/-- For large `Λ`, the central block has length at least `3d - 1`, so a short annihilator
exists (Section 5.1). -/
theorem exists_shortAnnihilator :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S),
      Nonempty (ShortAnnihilator C) := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (3 * CDeg / cOne))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 3 * CDeg / cOne ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1] with n hsc
  obtain ⟨hM2, _, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  -- the block is long enough
  have h3d : 3 * C.P.natDegree ≤ C.len := by
    have hdeg := C.degree_le
    have hlen := C.len_ge
    have hu : uZero Λs n = cOne * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by
      unfold uZero
      rw [show scaleR Λs n = scaleLam Λs n * ellOf n by
        rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp]
      ring
    have hΛd : 3 * CDeg ≤ cOne * Λs := by rw [div_le_iff₀ hc1] at hΛ2; linarith
    have hM0 : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have h1 : (3 * C.P.natDegree : ℝ) ≤ uZero Λs n := by
      rw [hu]
      calc (3 * C.P.natDegree : ℝ) ≤ 3 * (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) := by
            linarith
        _ = 3 * CDeg * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by ring
        _ ≤ cOne * Λs * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ ≤ cOne * scaleLam Λs n * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1.trans hlen
  have hcent := C.centered
  obtain ⟨A, h1, h2, h3, h4⟩ := short_annihilator C.minimal C.degree_pos C.start (by
    intro i hi
    have hag := C.agree (C.start + i) (by omega) (by omega)
    have hs := signWord_eq_one_or S.F (k := ((C.start + i : ℕ) : ℤ)) (by positivity) (by omega)
    simp only [Standing.Z] at hag
    push_cast at hag hs
    rcases hs with h | h
    · left; rw [h] at hag; exact_mod_cast hag
    · right; rw [h] at hag; exact_mod_cast hag)
  exact ⟨⟨A, h1, h2, h3, h4⟩⟩

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem standingBoundsHold : StandingBoundsHold standingConsts :=
  Classical.epsilon_spec standing_bounds

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem exists_spread {K : ℕ} (m : Fin K → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ τ : Fin K → ℝ, Function.Injective τ ∧ ∀ i, m i ≤ τ i ∧ τ i ≤ 2 * m i := by
  induction K with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ K ih =>
    obtain ⟨τ', hτ', hb⟩ := ih (fun i ↦ m i.succ) (fun i ↦ hm i.succ)
    have hinf : (Set.Icc (m 0) (2 * m 0)).Infinite :=
      Set.Icc_infinite (by linarith [hm 0])
    obtain ⟨x, hx, hxn⟩ := hinf.exists_notMem_finset (Finset.univ.image τ')
    refine ⟨Fin.cons x τ', Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ ↦ hxn ?_, hτ'⟩, ?_⟩
    · rw [← hi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hx
      · simpa using hb j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

end FilterData

/-- Definition `def:rational-filter` is consistent: pairwise distinct moved poles can be
chosen. -/
theorem exists_filterData (W : WorkingBlock C) {η : ℝ} (hu : (W.u : ℝ) ≤ n / 128)
    (hη : 0 < η) (hη' : η ≤ W.sigma / 8) : Nonempty (FilterData C W η) := by
  classical
  set s := C.Pc.roots.filter (fun a ↦ η < rootDrift a)
  set L := s.toList
  have hσ : 0 < W.sigma := by linarith
  set m : Fin L.length → ℝ := fun i ↦ max (2 * rootDrift (L.get i)) W.sigma
  obtain ⟨τ, hτinj, hτb⟩ := exists_spread m (fun i ↦ lt_of_lt_of_le hσ (le_max_right _ _))
  refine ⟨{
    u_le := hu
    eta_pos := hη
    eta_le := hη'
    K := L.length
    lam := L.get
    lam_spec := ?_
    tau := τ
    tau_lower := fun i ↦ (hτb i).1
    tau_upper := fun i ↦ (hτb i).2
    mu_injective := ?_ }⟩
  · rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  · intro i j hij
    apply hτinj
    have h := congrArg (fun w : ℂ ↦ ‖w‖) hij
    simp only [norm_neg, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero] at h
    exact Real.exp_injective h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem cEta_le : cEta ≤ 1 / 400 := by
  unfold cEta; have := min_le_left 1 cOne; linarith

theorem heights_constants :
    0 ≤ hgtC1 ∧ hgtC1 ≤ hgtC2 ∧ hgtC2 ≤ hgtCE ∧ hgtC3 + 4 / cOne ≤ hgtCE ∧ hgtCf ≤ hgtCE := by
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  -- comparison of the constants
  have hC1n : 0 ≤ hgtC1 := le_trans (by positivity) hgtC1_ge
  have hC12 : hgtC1 ≤ hgtC2 := by
    unfold hgtC2; have : 0 ≤ 16 / cOne := by positivity
    linarith
  have hlog16 : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
    have : 0 ≤ 16 * CDeg / cOne := by positivity
    linarith)
  have hC3n : 0 ≤ hgtC3 := by
    unfold hgtC3
    have : 0 ≤ (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) := by
      positivity
    have : 0 ≤ 64 * standingConsts.Ch / cOne := by positivity
    linarith
  have hlogf1 : 0 ≤ Real.log (2 * CDeg) := Real.log_nonneg (by linarith)
  have hlogf2 : 0 ≤ Real.log (1 / (4 * cEta ^ 2)) := Real.log_nonneg (by
    have := cEta_le
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hCfn : 0 ≤ hgtCf := by
    unfold hgtCf
    have : 0 ≤ standingConsts.Ch / cEta := by positivity
    linarith
  have hC2n : 0 ≤ hgtC2 := hC1n.trans hC12
  have hCE2 : hgtC2 ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  have hCE3 : hgtC3 + 4 / cOne ≤ hgtCE := by unfold hgtCE; linarith
  have hCEf : hgtCf ≤ hgtCE := by
    unfold hgtCE; have : 0 ≤ 4 / cOne := by positivity
    linarith
  exact ⟨hC1n, hC12, hCE2, hCE3, hCEf⟩

theorem hgtCE_pos : 0 < hgtCE := by
  obtain ⟨hC1n, hC12, hCE2, -, -⟩ := heights_constants
  have h1 := hgtC1_ge
  have : 0 < 40 / cOne := by have := cOne_pos; positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

open MeasureTheory

/-- The dyadic majorant `∑_k log 2 · 1[|α - c| < τ/2^k]` of `log⁺(τ/|α - c|)`. -/
noncomputable def dyadicLog (τ c α : ℝ) : ENNReal :=
  ∑' k : ℕ, (Set.Ioo (c - τ / 2 ^ k) (c + τ / 2 ^ k)).indicator
    (fun _ ↦ ENNReal.ofReal (Real.log 2)) α

theorem measurable_dyadicLog (τ c : ℝ) : Measurable (dyadicLog τ c) :=
  Measurable.tsum fun _ ↦ measurable_const.indicator measurableSet_Ioo

theorem lintegral_dyadicLog {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫⁻ α, dyadicLog τ c α = ENNReal.ofReal (4 * τ * Real.log 2) := by
  unfold dyadicLog
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_Ioo).aemeasurable]
  simp_rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hterm : ∀ k : ℕ, ENNReal.ofReal (Real.log 2) *
      ENNReal.ofReal (c + τ / 2 ^ k - (c - τ / 2 ^ k)) =
      ENNReal.ofReal (2 * τ * Real.log 2) * ENNReal.ofReal (1 / 2) ^ k := by
    intro k
    rw [← ENNReal.ofReal_mul hl2, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div_pow]
    field_simp
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 : ENNReal) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem dyadicLog_self {τ : ℝ} (hτ : 0 < τ) (c : ℝ) : dyadicLog τ c c = ⊤ := by
  unfold dyadicLog
  have : ∀ k : ℕ, (Set.Ioo (c - τ / 2 ^ k) (c + τ / 2 ^ k)).indicator
      (fun _ ↦ ENNReal.ofReal (Real.log 2)) c = ENNReal.ofReal (Real.log 2) := by
    intro k
    have hr : 0 < τ / 2 ^ k := by positivity
    exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩) _
  simp_rw [this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'

theorem log_le_dyadicLog {τ c α : ℝ} (hτ : 0 < τ) (hα : α ≠ c) (hfin : dyadicLog τ c α ≠ ⊤) :
    max 0 (Real.log (τ / |α - c|)) ≤ (dyadicLog τ c α).toReal := by
  have hd : 0 < |α - c| := abs_pos.mpr (sub_ne_zero.mpr hα)
  refine max_le ENNReal.toReal_nonneg ?_
  have hex : ∃ N : ℕ, τ / 2 ^ N ≤ |α - c| := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (τ / |α - c|) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hd] at hN
    rw [div_le_iff₀ (by positivity)]
    linarith
  classical
  set N := Nat.find hex with hNdef
  have hN : τ / 2 ^ N ≤ |α - c| := Nat.find_spec hex
  have hlt : ∀ k < N, |α - c| < τ / 2 ^ k := fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk)
  have hlog : Real.log (τ / |α - c|) ≤ N * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hd]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  have hsum : (N : ENNReal) * ENNReal.ofReal (Real.log 2) ≤ dyadicLog τ c α := by
    unfold dyadicLog
    calc (N : ENNReal) * ENNReal.ofReal (Real.log 2) =
          ∑ k ∈ range N, (Set.Ioo (c - τ / 2 ^ k) (c + τ / 2 ^ k)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.log 2)) α := by
          rw [sum_congr rfl fun k hk ↦ Set.indicator_of_mem (by
            have := abs_lt.mp (hlt k (mem_range.mp hk))
            exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩) _]
          simp
      _ ≤ _ := sum_le_tsum _
  have := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)] at this
  linarith

/-- An angle in `[a₀, a₀ + 4τ]` at which the logarithmic singularities at finitely many centres
are at most `log 2` each on average. -/
theorem exists_good_angle {ι : Type*} (s : Finset ι) (c : ι → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (a₀ : ℝ) :
    ∃ α ∈ Set.Icc a₀ (a₀ + 4 * τ), (∀ i ∈ s, α ≠ c i) ∧
      ∑ i ∈ s, max 0 (Real.log (τ / |α - c i|)) ≤ s.card * Real.log 2 := by
  set J := Set.Icc a₀ (a₀ + 4 * τ) with hJdef
  have hJ : volume J = ENNReal.ofReal (4 * τ) := by rw [Real.volume_Icc]; congr 1; ring
  have hJ0 : volume J ≠ 0 := by rw [hJ]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hJt : volume J ≠ ⊤ := by rw [hJ]; exact ENNReal.ofReal_ne_top
  set F : ℝ → ENNReal := fun α ↦ ∑ i ∈ s, dyadicLog τ (c i) α with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ ↦ measurable_dyadicLog τ (c i)
  obtain ⟨α, hαJ, hα⟩ := exists_le_setLAverage hJ0 hJt hFm.aemeasurable
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have havg : ⨍⁻ a in J, F a ∂volume ≤ s.card * ENNReal.ofReal (Real.log 2) := by
    rw [setLAverage_eq]
    calc (∫⁻ a in J, F a) / volume J ≤ (∫⁻ a, F a) / volume J := by
          gcongr; exact Measure.restrict_le_self
      _ = (s.card * ENNReal.ofReal (4 * τ * Real.log 2)) / ENNReal.ofReal (4 * τ) := by
          rw [hF, lintegral_finsetSum _ fun i _ ↦ measurable_dyadicLog τ (c i), hJ]
          simp [lintegral_dyadicLog hτ]
      _ = s.card * ENNReal.ofReal (Real.log 2) := by
          rw [mul_div_assoc]
          congr 1
          rw [show 4 * τ * Real.log 2 = Real.log 2 * (4 * τ) by ring,
            ENNReal.ofReal_mul hl2, mul_div_assoc,
            ENNReal.div_self (hJ ▸ hJ0) ENNReal.ofReal_ne_top, mul_one]
  have hFα : F α ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (hα.trans havg)
  have hfin : ∀ i ∈ s, dyadicLog τ (c i) α ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top hFα (single_le_sum (f := fun i ↦ dyadicLog τ (c i) α)
      (fun _ _ ↦ zero_le) hi)
  have hne : ∀ i ∈ s, α ≠ c i := by
    intro i hi h
    exact hfin i hi (h ▸ dyadicLog_self hτ (c i))
  refine ⟨α, hαJ, hne, ?_⟩
  calc ∑ i ∈ s, max 0 (Real.log (τ / |α - c i|))
      ≤ ∑ i ∈ s, (dyadicLog τ (c i) α).toReal :=
        sum_le_sum fun i hi ↦ log_le_dyadicLog hτ (hne i hi) (hfin i hi)
    _ = (F α).toReal := (ENNReal.toReal_sum hfin).symm
    _ ≤ (s.card * ENNReal.ofReal (Real.log 2)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
          (hα.trans havg)
    _ = s.card * Real.log 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hl2]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem mem_roots_rootPart {P : ℂ[X]} (hP : P.Monic) {Z : Finset ℂ} {b : ℂ}
    (hb : b ∈ (rootPart P Z).roots) : b ∈ Z ∧ b ∈ P.roots := by
  have hne := (monic_rootPart P Z).ne_zero
  have hroot := (mem_roots hne).mp hb
  refine ⟨?_, Multiset.mem_of_le (roots.le_of_dvd hP.ne_zero
    (Dvd.intro _ (monic_eq_rootPart_mul_rootCompl hP Z).symm)) hb⟩
  rw [IsRoot, rootPart, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨a, ha, h0⟩ := hroot
  rw [eval_pow, eval_sub, eval_X, eval_C] at h0
  have := eq_zero_of_pow_eq_zero h0
  rwa [sub_eq_zero.mp this]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem multiset_map_prod_eq (s : Multiset ℂ) (f : ℂ → ℝ) :
    (s.map f).prod = ∏ j : Fin s.toList.length, f s.toList[j.1] := by
  rw [Fin.prod_univ_fun_getElem]
  conv_lhs => rw [← Multiset.coe_toList s]
  rw [Multiset.map_coe, Multiset.prod_coe]

theorem prod_ge_of_logPlus {ι : Type*} (t : Finset ι) (x : ι → ℝ) (hx : ∀ j ∈ t, 0 < x j)
    {T L : ℝ} (hT : 0 < T) (h : ∑ j ∈ t, max 0 (Real.log (T / x j)) ≤ L) :
    T ^ t.card * Real.exp (-L) ≤ ∏ j ∈ t, x j := by
  have hprod : ∏ j ∈ t, x j = Real.exp (∑ j ∈ t, Real.log (x j)) := by
    rw [Real.exp_sum]; exact prod_congr rfl fun j hj ↦ (Real.exp_log (hx j hj)).symm
  have hT' : T ^ t.card = Real.exp (t.card * Real.log T) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hT _)]
  rw [hprod, hT', ← Real.exp_add, Real.exp_le_exp]
  have hle : ∀ j ∈ t, Real.log T - max 0 (Real.log (T / x j)) ≤ Real.log (x j) := fun j hj ↦ by
    rw [Real.log_div hT.ne' (hx j hj).ne']
    linarith [le_max_right 0 (Real.log T - Real.log (x j))]
  have hs := sum_le_sum hle
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  linarith

/-- A point of `[a₀, a₀ + 4T]` at which both products `∏_j |θ ∓ b_j|` are at least `(T/4)^N`. -/
theorem good_side_prod {N : ℕ} (b : Fin N → ℝ) {T : ℝ} (a₀ : ℝ) (hT : 0 < T) :
    ∃ θ ∈ Set.Icc a₀ (a₀ + 4 * T), ∀ σ : Bool,
      (T / 4) ^ N ≤ ∏ j, |θ - (if σ then b j else -b j)| := by
  set c : Fin N × Bool → ℝ := fun p ↦ if p.2 then b p.1 else -b p.1 with hc
  obtain ⟨θ, hθ, hne, hsum⟩ := exists_good_angle univ c hT a₀
  refine ⟨θ, hθ, fun σ ↦ ?_⟩
  set f : Fin N × Bool → ℝ := fun p ↦ max 0 (Real.log (T / |θ - c p|)) with hf
  have hsub : ∑ j, f (j, σ) ≤ ∑ p, f p := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    cases σ
    · linarith [le_max_left 0 (Real.log (T / |θ - c (j, true)|))]
    · linarith [le_max_left 0 (Real.log (T / |θ - c (j, false)|))]
  have hcard : (univ : Finset (Fin N × Bool)).card = 2 * N := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [hcard] at hsum
  have hpos : ∀ j ∈ (univ : Finset (Fin N)), 0 < |θ - c (j, σ)| := fun j _ ↦
    abs_pos.mpr (sub_ne_zero.mpr (hne (j, σ) (mem_univ _)))
  have h := prod_ge_of_logPlus univ (fun j ↦ |θ - c (j, σ)|) hpos hT (hsub.trans hsum)
  rw [card_univ, Fintype.card_fin] at h
  have e : (T / 4) ^ N = T ^ N * Real.exp (-(((2 * N : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_rpow (by norm_num), Real.exp_log (by positivity), div_pow]
    push_cast
    rw [Real.rpow_mul (by norm_num), Real.rpow_two, Real.rpow_natCast]
    norm_num [div_eq_mul_inv]
  rw [e]
  exact h

/-- Step 0 of Lemma `lem:root-count`: a rectangle `|Re ζ| ≤ η`, `|Im ζ| ≤ θ` with
`θ ∈ [θ₁, θ₁ + 7τ]` and `η ∈ [τ/8, τ/4]` on whose boundary
`∏_λ |ζ - ζ_λ| ≥ (τ/128)^{N_*}` (`eq:rectangle-separation`). -/
theorem exists_rectangle (s : Multiset ℂ) {τ : ℝ} (θ₁ : ℝ) (hτ : 0 < τ) :
    ∃ θ ∈ Set.Icc θ₁ (θ₁ + 7 * τ), ∃ η ∈ Set.Icc (τ / 8) (τ / 4),
      ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩,
        (τ / 128) ^ Multiset.card s ≤ (s.map fun a ↦ ‖ζ - rootZeta a‖).prod := by
  set L := s.toList with hL
  set N := L.length with hNdef
  have hN : Multiset.card s = N := (Multiset.length_toList s).symm
  obtain ⟨θ, hθ, hθp⟩ := good_side_prod (fun j : Fin N ↦ (rootZeta L[j.1]).im) θ₁
    (by positivity : (0 : ℝ) < 7 * τ / 4)
  obtain ⟨η, hη, hηp⟩ := good_side_prod (fun j : Fin N ↦ (rootZeta L[j.1]).re) (τ / 8)
    (by positivity : (0 : ℝ) < τ / 32)
  refine ⟨θ, ⟨hθ.1, by linarith [hθ.2]⟩, η, ⟨hη.1, by linarith [hη.2]⟩, ?_⟩
  intro ζ hζ
  rw [hN, multiset_map_prod_eq]
  have hT : (τ / 128) ^ N ≤ (7 * τ / 4 / 4) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
  have hT' : (τ / 128) ^ N = (τ / 32 / 4) ^ N := by ring
  have him_le : ∀ j : Fin N, |ζ.im - (rootZeta L[j.1]).im| ≤ ‖ζ - rootZeta L[j.1]‖ := fun j ↦ by
    rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hre_le : ∀ j : Fin N, |ζ.re - (rootZeta L[j.1]).re| ≤ ‖ζ - rootZeta L[j.1]‖ := fun j ↦ by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  rcases hζ with ⟨him | him, -⟩ | ⟨hre | hre, -⟩
  · change ζ.im = -θ at him
    refine (hT.trans (hθp false)).trans
      (prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_)
    refine le_trans (le_of_eq ?_) (him_le j)
    rw [him, ite_eq_right (Bool.false_ne_true), ← abs_neg]; ring_nf
  · change ζ.im = θ at him
    refine (hT.trans (hθp true)).trans
      (prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_)
    refine le_trans (le_of_eq ?_) (him_le j)
    rw [him, ite_eq_left rfl]
  · change ζ.re = -η at hre
    rw [hT']
    refine (hηp false).trans (prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_)
    refine le_trans (le_of_eq ?_) (hre_le j)
    rw [hre, ite_eq_right (Bool.false_ne_true), ← abs_neg]; ring_nf
  · change ζ.re = η at hre
    rw [hT']
    refine (hηp true).trans (prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_)
    refine le_trans (le_of_eq ?_) (hre_le j)
    rw [hre, ite_eq_left rfl]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem mem_zoneNear (F : FilterData C W η) {α : ℝ} {a : ℂ} :
    a ∈ zoneNear F α ↔ a ∈ F.Pret.roots ∧ rootAngle a < α := by
  rw [zoneNear, Finset.mem_filter, Multiset.mem_toFinset]

theorem zoneNear_spec (F : FilterData C W η) {α : ℝ} {a : ℂ} (ha : a ∈ zoneNear F α) :
    a ∈ F.retained ∧ a ∈ C.Pc.roots ∧ rootDrift a ≤ η ∧ rootAngle a < α := by
  obtain ⟨h1, h2⟩ := (mem_zoneNear F).mp ha
  obtain ⟨h3, h4⟩ := mem_roots_rootPart C.Pc_monic h1
  exact ⟨h3, h4, (F.mem_retained.mp h3).2, h2⟩

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

theorem card_filter_mono {α : Type*} {s : Multiset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    Multiset.card (s.filter p) ≤ Multiset.card (s.filter q) := by
  have : s.filter p = s.filter (fun x ↦ p x ∧ q x) :=
    Multiset.filter_congr fun x hx ↦ ⟨fun hp ↦ ⟨hp, h x hx hp⟩, And.left⟩
  rw [this]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx ↦ hx.2)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem rc_degree {n τ α₂ D₀ : ℝ} (hn : 0 ≤ n) (hτ : 0 < τ) (h16 : 16 * τ ≤ α₂)
    (hD₀ : 0 ≤ D₀) (hCL : 64 * D₀ * Real.log (α₂ / τ) ≤ n * τ * α₂) :
    D₀ ≤ n * (α₂ - 4 * τ) ^ 2 / 2 := by
  have hα₂0 : 0 < α₂ := by linarith
  have hlog16 : 2 ≤ Real.log (α₂ / τ) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hτ]
    have := Real.exp_one_lt_d9
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he2 : Real.exp 2 ≤ 16 := by rw [h3]; nlinarith [Real.exp_pos 1]
    have := mul_le_mul_of_nonneg_right he2 hτ.le
    linarith
  have h1 : 128 * D₀ ≤ n * τ * α₂ := by
    have := mul_le_mul_of_nonneg_left hlog16 (by positivity : (0 : ℝ) ≤ 64 * D₀)
    linarith
  have h2 : n * τ * α₂ ≤ n * α₂ ^ 2 / 16 := by
    have := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ n * α₂)
    nlinarith
  have h3 : (3 * α₂ / 4) ^ 2 ≤ (α₂ - 4 * τ) ^ 2 := pow_le_pow_left₀ (by positivity)
    (by linarith) 2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ n / 2)
  nlinarith

theorem rc_sigma {σ κ α₂ τ w M c₁ : ℝ} (hσκ : σ = 128 * κ) (hα₂κ : α₂ ≤ 2.02 * κ)
    (hκ128 : κ ≤ 1 / 128) (h16 : 16 * τ ≤ α₂) (hτ : 0 < τ) (hM0 : 0 < M) (hMτ : 1 ≤ M * τ)
    (hκhi : κ ≤ c₁ * w / M) (hc132 : c₁ ≤ 1 / 32) (hw : 1 ≤ w) :
    σ ≤ 1 ∧ 8 * τ ≤ σ ∧ σ ≤ 4 * w * τ := by
  refine ⟨by rw [hσκ]; linarith, by rw [hσκ]; linarith, ?_⟩
  rw [hσκ]
  have h1 : w / M ≤ w * τ := by
    rw [div_le_iff₀ hM0]
    have := mul_le_mul_of_nonneg_left hMτ (by linarith : (0 : ℝ) ≤ w)
    linarith
  have h2 : c₁ * w / M ≤ 1 / 32 * (w * τ) := by
    rw [mul_div_assoc]
    exact mul_le_mul hc132 h1 (by positivity) (by norm_num)
  linarith

theorem rc_scale {n M L ℓ τ α₂ : ℝ} (hM0 : 0 < M) (hMτ : 1 ≤ M * τ) (h16 : 16 * τ ≤ α₂)
    (hMR : M ^ 3 * (L * ℓ) ≤ n) (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ) :
    16 * L * M ^ 2 * ℓ ≤ n * α₂ := by
  have h1 : 16 / M ≤ α₂ := by
    have : 16 / M ≤ 16 * τ := by
      rw [div_le_iff₀ hM0]; linarith
    linarith
  have h2 : 16 * L * M ^ 2 * ℓ = 16 / M * (M ^ 3 * (L * ℓ)) := by field_simp
  rw [h2]
  calc 16 / M * (M ^ 3 * (L * ℓ)) ≤ α₂ * n :=
        mul_le_mul h1 hMR (by positivity) (by linarith [div_pos (by norm_num : (0:ℝ) < 16) hM0])
    _ = n * α₂ := by ring

/-- Lemma `lem:root-count`. Let `u ≤ n/128`, `τ ≥ 1/M` and `16τ ≤ α₂ ≤ α_t`, put
`D₀ = N_all(α₂) + 8T/τ`, and suppose `D₀ < r` and `n τ α₂ ≥ C_L D₀ log(α₂/τ)`
(`eq:root-count-hypotheses`). Then the number of roots of `P` of angle at most `α₂ - 16τ`,
with multiplicity, is at most `4 C_H M² ℓ²/(n τ α₂) + 8T/τ` (`eq:root-count-bound`). -/
theorem root_count__sol :
    ∃ CL : ℝ, 0 < CL ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S) (W : WorkingBlock C), (W.u : ℝ) ≤ n / 128 →
      ∀ τ α₂ : ℝ, 1 / (scaleM Λs n : ℝ) ≤ τ → 16 * τ ≤ α₂ → α₂ ≤ defectAngle n W.t →
      (Nall C.Pc α₂ : ℝ) + 8 * totalDrift C.Pc / τ < deficitScale Λs n →
      CL * ((Nall C.Pc α₂ : ℝ) + 8 * totalDrift C.Pc / τ) * Real.log (α₂ / τ) ≤
        n * τ * α₂ →
      ((C.Pc.roots.filter (fun a ↦ rootAngle a ≤ α₂ - 16 * τ)).card : ℝ) ≤
        4 * CHank * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / (n * τ * α₂) +
          8 * totalDrift C.Pc / τ := by
  classical
  obtain ⟨CF, hCF, hFS⟩ := far_sector
  have hCK := hgtCK_pos
  have hCE := hgtCE_pos
  have hCD : (1 : ℝ) ≤ CDeg := one_le_CDeg
  have hc1 := cOne_pos
  have hcη := cEta_pos
  have hc132 : cOne ≤ 1 / 32 := by
    unfold cOne
    have : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hcη400 : cEta ≤ 1 / 400 := by
    unfold cEta
    have := min_le_left 1 cOne
    linarith
  refine ⟨64, by norm_num, ?_⟩
  set Ctot := 4.5 * hgtCK + CDeg + CF + hgtCE + 5 with hCtot
  filter_upwards [hFS, filtered_defect_heights_prime, standingBoundsHold, exists_shortAnnihilator,
    defect_angle_range, agreement_parameter_ranges, (Classical.epsilon_spec hankel_count_constant).2,
    eventually_ge_atTop (max 1 Ctot)] with Λs hFS hH hstb hsa hdar hapr hHC hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛC : Ctot ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [hFS, hH, hstb, hsa, hdar, hapr, hHC, eventually_scale_comparison hΛ1]
    with n hFS hH hstb hsa hdar hapr hHC hsc
  intro S C W hu τ α₂ hτM h16 hαt hD0r hCL
  obtain ⟨A⟩ := hsa S C
  obtain ⟨⟨hdle, -, hdJ, hJu, hu4, -⟩, ⟨hTb, -⟩, -, -⟩ := hstb S C W A
  obtain ⟨hαlo, hαhi⟩ := hdar S C W hu
  obtain ⟨hw1, -, -, hκlo, hκhi⟩ := hapr S C W
  obtain ⟨hM2n, hMR, -, hΛlam, -, hrM⟩ := hsc
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM2 : (2 : ℝ) ≤ (scaleM Λs n : ℝ) := by exact_mod_cast hM2n
  set M := (scaleM Λs n : ℝ) with hMdef
  set ℓ := ellOf n with hℓdef
  set κ := W.kappa with hκdef
  set T := totalDrift C.Pc with hTdef
  have hM0 : 0 < M := by linarith
  have hℓ1 : 1 < ℓ := ellOf_gt_one n
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hτM
  have hMτ : 1 ≤ M * τ := by rwa [div_le_iff₀ hM0, mul_comm] at hτM
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκlo
  have hκ128 : κ ≤ 1 / 128 := by
    rw [hκdef, WorkingBlock.kappa, div_le_iff₀ hn0]; linarith
  have hσκ : W.sigma = 128 * κ := rfl
  have hα₂κ : α₂ ≤ 2.02 * κ := hαt.trans hαhi
  have hα₂1 : α₂ ≤ 1 / 16 := by linarith
  have hT0 : 0 ≤ T := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _
  have hNall0 : (0 : ℝ) ≤ Nall C.Pc α₂ := Nat.cast_nonneg _
  set D₀ := (Nall C.Pc α₂ : ℝ) + 8 * T / τ with hD₀
  have hD₀0 : 0 ≤ D₀ := by positivity
  -- Step 0: the rectangle
  obtain ⟨θ, hθ, η, hη, hsep⟩ := exists_rectangle (sepRoots C.Pc α₂) (α₂ - 15 * τ) hτ
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hθα : θ ≤ α₂ - 8 * τ := by linarith [hθ.2]
  have hη0 : 0 < η := by linarith [hη.1]
  have hητ : η ≤ τ / 4 := hη.2
  have hadm : W.Admissible η := by
    refine ⟨?_, by linarith⟩
    rw [div_le_iff₀ hM0]
    have := mul_le_mul_of_nonneg_right hη.1 hM0.le
    linarith
  obtain ⟨F⟩ := exists_filterData W hu hη0 (by rw [hσκ]; linarith)
  obtain ⟨⟨hK1, hK2, -, -⟩, -, -, ⟨hd1, hd2, hd3, -, -⟩, -, -⟩ := hH S C W η hadm F
  have hK8 : (F.K : ℝ) ≤ 8 * T / τ := by
    refine hK1.trans ?_
    rw [div_le_div_iff₀ hη0 hτ]
    have := mul_le_mul_of_nonneg_left (show τ ≤ 8 * η by linarith [hη.1]) hT0
    linarith
  -- the far angle
  obtain ⟨α, hαF⟩ := hFS S C W η hadm F τ (α₂ - 4 * τ) (by linarith) (by linarith) (by linarith)
  have hαI := hαF.1
  have hα₁α : α₂ - 4 * τ ≤ α := hαI.1
  have hαα : α ≤ α₂ := by linarith [hαI.2]
  -- the main estimate
  set k := ∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a with hk
  have hkb : (k : ℝ) ≤ 4 * CHank * M ^ 2 * ℓ ^ 2 / (n * τ * α₂) := by
    have hCH := (Classical.epsilon_spec hankel_count_constant).1
    have ht1 : 1 ≤ W.t := by
      have : ((n - 2 * W.t : ℕ) : ℝ) < n := by
        have : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128 := hu
        linarith
      have : n - 2 * W.t < n := by exact_mod_cast this
      omega
    have h8d : 8 * C.d < n - 2 * W.t := by
      have h1 : (8 * C.d : ℝ) < W.u := by linarith
      exact_mod_cast h1
    have hNear : (Multiset.card (nearRoots F α) : ℝ) ≤ Nall C.Pc α₂ := by
      unfold Nall nearRoots
      exact_mod_cast card_filter_mono (p := fun a ↦ a ∈ zoneNear F α)
        (q := fun a ↦ rootAngle a < α₂) fun a _ ha ↦ by linarith [(zoneNear_spec F ha).2.2.2]
    have hSep : (Multiset.card (sepRoots C.Pc α₂) : ℝ) ≤ D₀ := by
      have : (Multiset.card (sepRoots C.Pc α₂) : ℝ) ≤ Nall C.Pc α₂ := by
        unfold Nall sepRoots
        exact_mod_cast card_filter_mono
          (p := fun a ↦ rootAngle a < α₂ ∧ rootDrift a ≤ 2 * α₂)
          (q := fun a ↦ rootAngle a < α₂) fun a _ ha ↦ ha.1
      have : (0 : ℝ) ≤ 8 * T / τ := by positivity
      linarith
    have hDsum : ((Multiset.card (nearRoots F α) + F.K : ℕ) : ℝ) ≤ D₀ := by
      push_cast; linarith
    have hDr : Multiset.card (nearRoots F α) + F.K < deficitScale Λs n := by
      have : ((Multiset.card (nearRoots F α) + F.K : ℕ) : ℝ) < deficitScale Λs n := by
        linarith
      exact_mod_cast this
    obtain ⟨hσ1, hσ8, hσw⟩ := rc_sigma hσκ hα₂κ hκ128 h16 hτ hM0 hMτ hκhi hc132 hw1
    have hκn : 1 / (n : ℝ) ≤ κ := by
      rw [hκdef, WorkingBlock.kappa]
      have : (1 : ℝ) ≤ W.u := by
        have : 1 ≤ W.u := by unfold WorkingBlock.u; omega
        exact_mod_cast this
      exact div_le_div_of_nonneg_right this hn0.le
    have hlam1 : 1 ≤ scaleLam Λs n := hΛ1.trans hΛlam
    have hR : scaleR Λs n = scaleLam Λs n * ℓ := by
      rw [scaleLam, hℓdef]; field_simp [(by linarith : (0 : ℝ) < ellOf n).ne']
    rw [hR] at hMR
    have hscale := rc_scale hM0 hMτ h16 hMR (by linarith) (by linarith)
    exact inner_count_le F hαF hτ hθ0 hητ hθα h16 hαα hα₁α hα₂κ hα₂1 hαt hσ1 hσ8 hσw hw1 ht1
      hsep hDr (hDsum.trans (rc_degree hn0.le hτ h16 hD₀0 hCL)) hSep hCL (hK1.trans hK2)
      hd1 hd2 hd3 h8d hdle hκn hlam1 hscale (by linarith) (by linarith) hMτ hCF.le
      (hHC S C) hCH
  have hcount := count_le_inner_add_removed F (α := α) hθ0 (θ₁ := α₂ - 16 * τ)
    (by linarith [hθ.1]) (by linarith)
    (fun a ha hd hang hb ↦ by
      have hs : a ∈ sepRoots C.Pc α₂ := Multiset.mem_filter.mpr ⟨ha, by linarith, by linarith⟩
      have := hsep _ hb
      rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, hs, by rw [sub_self, norm_zero]⟩)]
        at this
      exact absurd this (not_le.mpr (pow_pos (by positivity) _)))
  rw [← hk] at hcount
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.root_count__sol := @SymBoolFunc.root_count__sol
