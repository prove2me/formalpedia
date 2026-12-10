-- Prove2me | solution 1 for GuhaEPnI.MinOutput.minimum_output_entropy_conjectures
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T02:41:37.31288+00:00
-- url     : https://prove2.me/submissions/3a36c741-9fad-464b-862e-5ce79f75d6ba
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_20.hex_84.Def_GuhaEPnI_MinOutput_States
import Theorems.hex_e9.hex_6b.Thm_OAI_EntropyPhotonNumber_entropy_photon_number_inequality
import Theorems.hex_fb.hex_c8.Thm_GuhaEPnI_MinOutput_g_properties
import Theorems.hex_e8.hex_67.Thm_GuhaEPnI_MinOutput_gInv_properties
import Theorems.hex_1a.hex_55.Thm_GuhaEPnI_MinOutput_pure_entropy
import Theorems.hex_04.hex_2e.Thm_GuhaEPnI_MinOutput_thermal_entropy
import Theorems.hex_96.hex_b8.Thm_GuhaEPnI_MinOutput_thermal_exists
import Theorems.hex_e4.hex_02.Thm_GuhaEPnI_MinOutput_vacuum_thermal_output


open scoped BigOperators ComplexConjugate
open OAI.EntropyPhotonNumber

noncomputable section

namespace Aux759

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*}

theorem basis_hasSum_norm_sq (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert! h using 1
  · ext i
    simp only [Complex.reCLM_apply]
    conv_rhs => rw [← inner_conj_symm x (b i), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [← Complex.ofReal_pow]

theorem sqrt_inner_eq {T : E →L[ℂ] E} (hT : T.IsPositive) (x : E) :
    (inner ℂ x (T x)).re = ‖CFC.sqrt T x‖ ^ 2 := by
  have hn : 0 ≤ T := (ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT
  have hs : (CFC.sqrt T).IsSymmetric :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg T)).isSymmetric
  have he : CFC.sqrt T (CFC.sqrt T x) = T x := by
    simpa [pow_two] using congrArg (fun A : E →L[ℂ] E => A x) (CFC.sq_sqrt T hn)
  have hr : inner ℂ x (CFC.sqrt T (CFC.sqrt T x)) =
      inner ℂ (CFC.sqrt T x) (CFC.sqrt T x) := by
    exact (hs x (CFC.sqrt T x)).symm
  rw [← he, hr]
  simp [← Complex.ofReal_pow]

theorem quadratic_le_trace_mul_norm_sq (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) (x : E) :
    (inner ℂ x (T x)).re ≤ τ * ‖x‖ ^ 2 := by
  let S := CFC.sqrt T
  have hs : S.IsSymmetric :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg T)).isSymmetric
  have ht' : HasSum (fun i => ‖S (b i)‖ ^ 2) τ := by
    simpa only [sqrt_inner_eq hT] using ht
  rw [sqrt_inner_eq hT, ← (basis_hasSum_norm_sq b (S x)).tsum_eq,
    ← ht'.tsum_eq, ← tsum_mul_right]
  apply Summable.tsum_le_tsum
  · intro i
    have he : inner ℂ (b i) (S x) = inner ℂ (S (b i)) x := (hs (b i) x).symm
    rw [he]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (S (b i)) x) 2
  · exact (basis_hasSum_norm_sq b (S x)).summable
  · exact ht'.summable.mul_right _

theorem operator_le_trace_smul_id (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) :
    T ≤ (τ : ℂ) • ContinuousLinearMap.id ℂ E := by
  rw [ContinuousLinearMap.le_def]
  refine ⟨?_, ?_⟩
  · exact (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.id).sub hT.isSymmetric
  · intro x
    change 0 ≤ (inner ℂ (((τ : ℂ) • ContinuousLinearMap.id ℂ E - T) x) x).re
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left,
      hT.inner_left_eq_inner_right x x]
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
      sub_nonneg.mpr (quadratic_le_trace_mul_norm_sq b hT ht x)

theorem norm_le_trace (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : T.IsPositive) {τ : ℝ}
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) τ) : ‖T‖ ≤ τ := by
  have hn : 0 ≤ τ := ht.nonneg (fun i => hT.re_inner_nonneg_right (b i))
  have h := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT) (operator_le_trace_smul_id b hT ht)
  apply h.trans
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn ContinuousLinearMap.norm_id_le

def entropyOperator (T : E →L[ℂ] E) : E →L[ℂ] E := cfc Real.negMulLog T

theorem entropyOperator_eq_complex {T : E →L[ℂ] E} (hs : T.IsSymmetric) :
    entropyOperator T = cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T := by
  rw [entropyOperator, cfc_real_eq_complex Real.negMulLog hs.isSelfAdjoint]
  congr 1
  funext z
  simp [Real.negMulLog_def]

theorem entropyOperator_positive {T : E →L[ℂ] E} (hp : T.IsPositive) (hn : ‖T‖ ≤ 1) :
    (entropyOperator T).IsPositive := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    have : entropyOperator T = 0 := Subsingleton.elim _ _
    rw [this]
    exact ContinuousLinearMap.isPositive_zero
  | inr h =>
    apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
    exact cfc_nonneg (fun x hx => Real.negMulLog_nonneg
    (spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hp) hx)
    ((Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans hn)))

theorem entropy_nonneg_gen (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E} (hp : T.IsPositive)
    (ht : HasSum (fun i => (inner ℂ (b i) (T (b i))).re) 1) :
    0 ≤ ∑' k, (inner ℂ (b k) (entropyOperator T (b k))).re := by
  exact tsum_nonneg (fun k =>
    (entropyOperator_positive hp (norm_le_trace b hp ht)).re_inner_nonneg_right (b k))

end Aux759

def numberBasis759 (n : ℕ) : HilbertBasis (NumberIndex n) ℂ (Fock n) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

@[simp] theorem numberBasis759_apply (n : ℕ) (k : NumberIndex n) :
    numberBasis759 n k = numberKet k := by
  classical
  exact ((numberBasis759 n).repr_symm_single k).symm

theorem entropy_nonneg759 {n : ℕ} (ρ : State n) : 0 ≤ entropy ρ := by
  have ht : HasSum (fun k => (inner ℂ (numberBasis759 n k) (ρ.op (numberBasis759 n k))).re) 1 := by
    simpa only [numberBasis759_apply, entry] using ρ.trace_one
  have h := Aux759.entropy_nonneg_gen (numberBasis759 n) ρ.positive ht
  have heq : Aux759.entropyOperator ρ.op =
      cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) ρ.op :=
    Aux759.entropyOperator_eq_complex ρ.positive.isSymmetric
  rw [heq] at h
  simpa only [entropy, entry, numberBasis759_apply] using h

end

open scoped BigOperators ComplexConjugate
open OAI.EntropyPhotonNumber
open InnerProductSpace
open GuhaEPnI.MinOutput

noncomputable section

theorem numberKet_inner {n : ℕ} (a b : NumberIndex n) :
    inner ℂ (numberKet a) (numberKet b) = if a = b then 1 else 0 := by
  classical
  simp only [numberKet]
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply]

theorem numberKet_norm {n : ℕ} (a : NumberIndex n) : ‖numberKet a‖ = 1 := by
  classical
  simp only [numberKet]
  rw [lp.norm_single]
  · simp
  · norm_num

def vacuumOp (n : ℕ) : Fock n →L[ℂ] Fock n :=
  rankOne ℂ (numberKet (0 : NumberIndex n)) (numberKet 0)

theorem vacuumOp_entry {n : ℕ} (k l : NumberIndex n) :
    entry (vacuumOp n) k l = if k = 0 ∧ l = 0 then 1 else 0 := by
  classical
  simp only [vacuumOp, entry, rankOne_apply, inner_smul_right, numberKet_inner]
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [hk, hl, eq_comm]

def vacuumState (n : ℕ) : State n where
  op := vacuumOp n
  positive := isPositive_rankOne_self _
  trace_one := by
    have h0 : ∀ b : NumberIndex n, b ≠ 0 → (entry (vacuumOp n) b b).re = 0 := by
      intro b hb
      rw [vacuumOp_entry]
      simp [hb]
    have h := hasSum_single (0 : NumberIndex n) h0
    have hval : (entry (vacuumOp n) 0 0).re = 1 := by
      rw [vacuumOp_entry]
      simp
    rw [hval] at h
    exact h


theorem vacuumState_isVacuum {n : ℕ} : IsVacuum (vacuumState n) := by
  intro k l
  exact vacuumOp_entry k l

theorem vacuumState_isPure {n : ℕ} : IsPure (vacuumState n) := by
  refine ⟨numberKet 0, numberKet_norm 0, ?_⟩
  intro k l
  classical
  simp only [vacuumState, vacuumOp, entry, rankOne_apply, inner_smul_right, numberKet_inner]
  -- RHS: (numberKet 0) k * conj ((numberKet 0) l)
  have hk : (numberKet (0 : NumberIndex n)) k = if k = 0 then 1 else 0 := by
    simp [numberKet, lp.single_apply, Pi.single_apply]
  have hl2 : (numberKet (0 : NumberIndex n)) l = if l = 0 then 1 else 0 := by
    simp [numberKet, lp.single_apply, Pi.single_apply]
  rw [hk, hl2]
  by_cases hkk : k = 0 <;> by_cases hl : l = 0 <;> simp [hkk, hl, eq_comm]

theorem vacuumState_zeroMean {n : ℕ} : IsZeroMeanField (vacuumState n) := by
  intro j
  -- each term is 0
  have hterm : ∀ k : NumberIndex n,
      (Real.sqrt ((k j : ℝ) + 1) : ℂ) *
        entry (vacuumState n).op (Function.update k j (k j + 1)) k = 0 := by
    intro k
    have hentry : entry (vacuumState n).op (Function.update k j (k j + 1)) k = 0 := by
      show entry (vacuumOp n) _ _ = 0
      rw [vacuumOp_entry]
      simp only [ite_eq_right_iff]
      intro h
      have h1 : Function.update k j (k j + 1) = 0 := h.1
      have h2 : k = 0 := h.2
      have := congrFun h1 j
      simp [Function.update_self, h2] at this
    rw [hentry, mul_zero]
  have hz : HasSum (fun k : NumberIndex n =>
      (Real.sqrt ((k j : ℝ) + 1) : ℂ) * entry (vacuumState n).op (Function.update k j (k j + 1)) k) 0 := by
    have h0 : HasSum (fun _ : NumberIndex n => (0 : ℂ)) 0 := hasSum_zero
    have hfun : (fun k : NumberIndex n =>
        (Real.sqrt ((k j : ℝ) + 1) : ℂ) * entry (vacuumState n).op (Function.update k j (k j + 1)) k)
        = fun _ => (0 : ℂ) := funext hterm
    rw [hfun]
    exact h0
  exact hz

theorem vacuumState_finiteEnergy {n : ℕ} : FiniteEnergy (vacuumState n) := by
  unfold FiniteEnergy
  have hterm : ∀ k : NumberIndex n,
      (totalNumber k : ℝ) * (entry (vacuumState n).op k k).re = 0 := by
    intro k
    show (totalNumber k : ℝ) * (entry (vacuumOp n) k k).re = 0
    rw [vacuumOp_entry]
    by_cases hk : k = 0
    · simp [hk, totalNumber]
    · simp [hk]
  exact summable_zero.congr (fun k => (hterm k).symm)

end

open OAI.EntropyPhotonNumber
open GuhaEPnI.MinOutput

theorem solution (n : ℕ) (hn : 1 ≤ n)
    (η : ℝ) (hη : η ∈ Set.Icc 0 1) (K : ℝ) (hK : 0 ≤ K) :
    ((∀ ρA ρB ρC : State n, IsPure ρA → IsZeroMeanField ρA → FiniteEnergy ρA →
        IsThermal K ρB → IsBeamSplitterOutput η ρA ρB ρC →
        (n : ℝ) * g ((1 - η) * K) ≤ entropy ρC) ∧
      (∀ ρA ρB ρC : State n, IsVacuum ρA → IsThermal K ρB → IsBeamSplitterOutput η ρA ρB ρC →
        entropy ρC = (n : ℝ) * g ((1 - η) * K)) ∧
      (∃ ρA ρB ρC : State n, IsVacuum ρA ∧ IsPure ρA ∧ IsZeroMeanField ρA ∧
        FiniteEnergy ρA ∧ IsThermal K ρB ∧ IsBeamSplitterOutput η ρA ρB ρC)) ∧
    ((∀ ρA ρB ρC : State n, IsVacuum ρA → FiniteEnergy ρB → entropy ρB = (n : ℝ) * g K →
        IsBeamSplitterOutput η ρA ρB ρC → (n : ℝ) * g ((1 - η) * K) ≤ entropy ρC) ∧
      (∀ ρB : State n, IsThermal K ρB → FiniteEnergy ρB ∧ entropy ρB = (n : ℝ) * g K)) := by
  obtain ⟨hgInv_g, hg_gInv, hgInv_nonneg, hgInv_mono, -⟩ := gInv_properties
  obtain ⟨hg_nonneg, hg_mono, -⟩ := g_properties
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hη0 : (0:ℝ) ≤ η := hη.1
  have h1η : (0:ℝ) ≤ 1 - η := by have h := hη.2; linarith
  have hK' : (0:ℝ) ≤ (1 - η) * K := mul_nonneg h1η hK
  -- key conversion: t ≥ 0, t ≤ gInv (s) with s = entropy ρC / n ≥ 0  ⇒  n * g t ≤ entropy ρC
  have key : ∀ (t : ℝ) (ρC : State n), 0 ≤ t → t ≤ gInv (entropy ρC / n) →
      (n:ℝ) * g t ≤ entropy ρC := by
    intro t ρC ht0 ht
    have hs : 0 ≤ entropy ρC / n := div_nonneg (entropy_nonneg759 ρC) hnR.le
    have hgt : g t ≤ g (gInv (entropy ρC / n)) :=
      hg_mono (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr (hgInv_nonneg _ hs)) ht
    rw [hg_gInv _ hs] at hgt
    have := mul_le_mul_of_nonneg_left hgt hnR.le
    rwa [mul_div_cancel₀ _ hnR.ne'] at this
  -- vacuum entropy = 0 (via pure_entropy applied to the constructed vacuum,
  -- entries determine the State op?  NO: IsVacuum ρA and IsPure (vacuumState)
  -- are different States possibly; but IsPure ρA for arbitrary ρA with IsVacuum:
  -- entries of ρA.op are those of vacuumOp, and vacuumOp is the pure ψ=ket0
  -- projector, so ρA is pure: entrywise proof.)
  have vacuum_pure : ∀ ρA : State n, IsVacuum ρA → IsPure ρA := by
    intro ρA hv
    refine ⟨numberKet 0, numberKet_norm 0, ?_⟩
    intro k l
    rw [hv k l]
    classical
    have hk : (numberKet (0 : NumberIndex n)) k = if k = 0 then 1 else 0 := by
      simp [numberKet, lp.single_apply, Pi.single_apply]
    have hl : (numberKet (0 : NumberIndex n)) l = if l = 0 then 1 else 0 := by
      simp [numberKet, lp.single_apply, Pi.single_apply]
    rw [hk, hl]
    by_cases hkk : k = 0 <;> by_cases hll : l = 0 <;> simp [hkk, hll]
  have vacuum_entropy : ∀ ρA : State n, IsVacuum ρA → entropy ρA = 0 := by
    intro ρA hv
    exact pure_entropy n ρA (vacuum_pure ρA hv)
  have vacuum_finiteEnergy : ∀ ρA : State n, IsVacuum ρA → FiniteEnergy ρA := by
    intro ρA hv
    unfold FiniteEnergy
    have hterm : ∀ k : NumberIndex n,
        (totalNumber k : ℝ) * (entry ρA.op k k).re = 0 := by
      intro k
      rw [hv k k]
      by_cases hk : k = 0
      · simp [hk, totalNumber]
      · simp [hk]
    exact summable_zero.congr (fun k => (hterm k).symm)
  have vacuum_zeroMean : ∀ ρA : State n, IsVacuum ρA → IsZeroMeanField ρA := by
    intro ρA hv j
    have hterm : ∀ k : NumberIndex n,
        (Real.sqrt ((k j : ℝ) + 1) : ℂ) *
          entry ρA.op (Function.update k j (k j + 1)) k = 0 := by
      intro k
      have hentry : entry ρA.op (Function.update k j (k j + 1)) k = 0 := by
        rw [hv]
        simp only [ite_eq_right_iff]
        intro h
        have h1 : Function.update k j (k j + 1) = 0 := h.1
        have h2 : k = 0 := h.2
        have := congrFun h1 j
        simp [Function.update_self, h2] at this
      rw [hentry, mul_zero]
    have hfun : (fun k : NumberIndex n =>
        (Real.sqrt ((k j : ℝ) + 1) : ℂ) * entry ρA.op (Function.update k j (k j + 1)) k)
        = fun _ => (0 : ℂ) := funext hterm
    rw [hfun]
    exact hasSum_zero
  -- lower bound from a given entropy-ρB value and entropy-ρA value=gInv 0
  -- EPnI step, packaged:
  have epni_bound : ∀ (ρA ρB ρC : State n), FiniteEnergy ρA → FiniteEnergy ρB →
      entropy ρA = 0 → entropy ρB = (n:ℝ) * g K → IsBeamSplitterOutput η ρA ρB ρC →
      (n:ℝ) * g ((1 - η) * K) ≤ entropy ρC := by
    intro ρA ρB ρC hEA hEB hentA hentB hC
    have hB' : entropy ρB / n = g K := by
      rw [hentB]
      field_simp
    have h_epni := OAI.EntropyPhotonNumber.entropy_photon_number_inequality n hn ρA ρB ρC hEA hEB η hη hC
    rw [hentA, hB', hgInv_g K hK] at h_epni
    -- η * gInv (0/n) + (1-η)*K ≤ gInv (entropy ρC / n); gInv 0 = 0 since g 0 = 0
    have hg0 : gInv (0:ℝ) = 0 := by
      have h1 : gInv (g 0) = 0 := hgInv_g 0 le_rfl
      have h2 : g (0:ℝ) = 0 := by simp [g]
      rw [h2] at h1
      exact h1
    simp only [zero_div, hg0] at h_epni
    have hle : (1 - η) * K ≤ gInv (entropy ρC / n) := by
      have := h_epni
      simp at this ⊢
      linarith [this]
    exact key _ ρC hK' hle
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · -- Conjecture 1 lower bound
      intro ρA ρB ρC hpure _hzero hEA hBtherm hC
      have hB := thermal_entropy n K ρB hK hBtherm
      exact epni_bound ρA ρB ρC hEA hB.1 (pure_entropy n ρA hpure) hB.2 hC
    · -- vacuum + thermal equality
      intro ρA ρB ρC hvac hBtherm hC
      have hth := thermal_entropy n K ρB hK hBtherm
      have hvt := vacuum_thermal_output n η K hη hK ρA ρB hvac hBtherm
      have hCth : IsThermal ((1 - η) * K) ρC := hvt.2 ρC hC
      have hCth' := thermal_entropy n ((1 - η) * K) ρC hK' hCth
      exact hCth'.2
    · -- existence
      obtain ⟨ρB, hBtherm⟩ := thermal_exists n K hK
      have hvt := vacuum_thermal_output n η K hη hK (vacuumState n) ρB vacuumState_isVacuum hBtherm
      obtain ⟨ρC, hC⟩ := hvt.1
      exact ⟨vacuumState n, ρB, ρC, vacuumState_isVacuum, vacuumState_isPure,
        vacuumState_zeroMean, vacuumState_finiteEnergy, hBtherm, hC⟩
  · refine ⟨?_, ?_⟩
    · -- Conjecture 2 lower bound
      intro ρA ρB ρC hvac hEB hentB hC
      exact epni_bound ρA ρB ρC (vacuum_finiteEnergy ρA hvac) hEB (vacuum_entropy ρA hvac) hentB hC
    · -- thermal admissibility
      intro ρB hBtherm
      exact thermal_entropy n K ρB hK hBtherm