-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.quantum_one_pca_rescaled
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:50:59.399004+00:00
-- url     : https://prove2.me/submissions/90357fca-8acb-47fd-af46-24bfa61b0af5

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run
import Theorems.hex_06.hex_14.Thm_QuantumOnePCA369_PauliPCA_quantum_one_pca_const
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder InnerProductSpace
namespace QuantumOnePCA369.PauliPCA
namespace RSCaux
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma zval1 : (1 : ZMod 2).val = 1 := rfl
lemma zoneone : (1 : ZMod 2) + 1 = 0 := rfl
lemma zone_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zzero_ne : (0 : ZMod 2) ≠ 1 := by decide
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) :
    ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp [tensorQ, Matrix.conjTranspose_apply, star_prod]
lemma obs_herm (b : PauliBasis) : b.obsᴴ = b.obs := by
  cases b <;> ext u v <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, sgn, zval1,
      zoneone, zone_ne, zzero_ne]
lemma sgn_star (y : ZMod 2) : star (sgn y) = sgn y := by
  rcases zmod2_cases y with rfl | rfl <;> simp [sgn, zval1]
lemma proj_herm (b : PauliBasis) (y : ZMod 2) : (b.proj y)ᴴ = b.proj y := by
  unfold PauliBasis.proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    obs_herm, Matrix.conjTranspose_one, sgn_star]
  simp
lemma born_cast {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.IsHermitian)
    (θ : PauliSetting n) (y : Bits n) :
    ((bornProb ρ θ y : ℝ) : ℂ) = (ρ * tensorQ (fun j => (θ j).proj (y j))).trace := by
  unfold bornProb
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, tensorQ_conjTranspose, hρ.eq]
  simp only [proj_herm]
  exact Matrix.trace_mul_comm _ _
lemma tensor_sum {n : ℕ} (θ : PauliSetting n) (h : Fin n → ZMod 2 → ℂ) :
    ∑ y : Bits n, (∏ i, h i (y i)) • tensorQ (fun i => (θ i).proj (y i)) =
      tensorQ (fun i => ∑ β, h i β • (θ i).proj β) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorQ]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]
lemma tensorQ_one {n : ℕ} :
    tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma proj_sum (b : PauliBasis) : ∑ β, b.proj β = 1 := by
  rw [sum_zmod2]
  simp only [PauliBasis.proj, sgn, ZMod.val_zero, zval1, pow_zero, pow_one, one_smul, neg_smul]
  rw [← smul_add]
  ext u v; simp [Matrix.add_apply, Matrix.smul_apply]; ring
theorem born_sum_one_c {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, ((bornProb ρ θ y : ℝ) : ℂ) = 1 := by
  simp only [born_cast hρ.1.isHermitian]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  have := tensor_sum θ (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_smul] at this
  rw [this]
  simp only [proj_sum, tensorQ_one, Matrix.mul_one, hρ.2]
theorem born_sum_one {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, bornProb ρ θ y = 1 := by
  have := born_sum_one_c hρ θ
  rw [← Complex.ofReal_sum] at this
  exact_mod_cast this
noncomputable def pvec : PauliBasis → ZMod 2 → ZMod 2 → ℂ
  | .Z, y => fun a => if a = y then 1 else 0
  | .X, y => fun a => sgn (a * y)
  | .Y, y => fun a => if a = 0 then 1 else Complex.I * sgn y
noncomputable def pcoef : PauliBasis → ℝ
  | .Z => 1
  | .X => 1 / 2
  | .Y => 1 / 2
lemma pcoef_nonneg (b : PauliBasis) : 0 ≤ pcoef b := by
  cases b <;> norm_num [pcoef]
lemma proj_rank_one (b : PauliBasis) (y : ZMod 2) :
    b.proj y = ((pcoef b : ℝ) : ℂ) • Matrix.vecMulVec (pvec b y) (star (pvec b y)) := by
  cases b <;> ext u v <;>
    rcases zmod2_cases y with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliX, pauliY, pauliZ, pvec, pcoef, sgn, zval1,
      zoneone, zone_ne, zzero_ne, Matrix.vecMulVec_apply] <;> norm_num [Complex.ext_iff]
theorem born_nonneg {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.PosSemidef)
    (θ : PauliSetting n) (y : Bits n) : 0 ≤ bornProb ρ θ y := by
  set V : Bits n → ℂ := fun a => ∏ j, pvec (θ j) (y j) (a j) with hV
  have ht : tensorQ (fun j => (θ j).proj (y j)) =
      ((∏ j, pcoef (θ j) : ℝ) : ℂ) • Matrix.vecMulVec V (star V) := by
    ext a b
    simp only [tensorQ, proj_rank_one, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.star_apply, hV, star_prod, Complex.ofReal_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hq : (ρ * Matrix.vecMulVec V (star V)).trace = star V ⬝ᵥ (ρ *ᵥ V) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  unfold bornProb
  rw [ht, Matrix.mul_smul, Matrix.trace_smul, hq, smul_eq_mul, Complex.re_ofReal_mul]
  apply mul_nonneg (Finset.prod_nonneg fun j _ => pcoef_nonneg _)
  have h0 := hρ.dotProduct_mulVec_nonneg V
  exact (Complex.nonneg_iff.mp h0).1
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory MITMSynthesis
theorem weight_nonneg {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : ρ.PosSemidef) (r : P.Rand) (y : P.Copy → Bits n) : 0 ≤ P.weight ρ r y := by
  unfold PauliProtocol.weight
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun c _ => born_nonneg hρ _ _)
theorem prob_nonneg {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : ρ.PosSemidef) (E : P.Rand → (P.Copy → Bits n) → Prop) : 0 ≤ P.prob ρ E := by
  unfold PauliProtocol.prob
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact weight_nonneg P hρ r y
  · exact le_rfl
theorem prob_mono {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : ρ.PosSemidef) (E F : P.Rand → (P.Copy → Bits n) → Prop)
    (h : ∀ r y, E r y → F r y) : P.prob ρ E ≤ P.prob ρ F := by
  unfold PauliProtocol.prob
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hE : E r y
  · rw [if_pos hE, if_pos (h r y hE)]
  · rw [if_neg hE]
    split_ifs
    · exact weight_nonneg P hρ r y
    · exact le_rfl
lemma polylog_cmp (n : ℕ) (Δ η η' ε K : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hε : 0 < ε) (hK : 1 ≤ K)
    (hη' : 0 < η') (hηη : η' ≤ η) :
    1 ≤ polylogL n Δ η ε ∧ 1 ≤ polylogL n Δ η' (ε / K) ∧
      polylogL n Δ η' (ε / K) ≤ (1 + Real.log K) * polylogL n Δ η ε := by
  have hK0 : 0 < K := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l1 : 0 ≤ Real.log (2 + 1 / ε) := Real.log_nonneg (by have : 0 < 1 / ε := by positivity
                                                            linarith)
  have l2 : 0 ≤ Real.log (2 + 1 / Δ) := Real.log_nonneg (by have : 0 < 1 / Δ := by positivity
                                                            linarith)
  have l3 : 0 ≤ Real.log (2 + η) := Real.log_nonneg (by linarith)
  have l3' : 0 ≤ Real.log (2 + η') := Real.log_nonneg (by linarith)
  have l1' : 0 ≤ Real.log (2 + 1 / (ε / K)) := Real.log_nonneg (by
    have : 0 < 1 / (ε / K) := by positivity
    linarith)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hA : Real.log (2 + 1 / (ε / K)) ≤ Real.log K + Real.log (2 + 1 / ε) := by
    rw [← Real.log_mul hK0.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [one_div_div, mul_add, mul_one_div]
    nlinarith
  have hB : Real.log (2 + η') ≤ Real.log (2 + η) := Real.log_le_log (by linarith) (by linarith)
  unfold polylogL
  refine ⟨by linarith, by linarith, ?_⟩
  have hL1 : 1 ≤ (n : ℝ) + Real.log (2 + 1 / ε) + Real.log (2 + 1 / Δ) + Real.log (2 + η) := by
    linarith
  nlinarith
lemma rpow_cmp (L L' K1 a : ℝ) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hK1 : 0 ≤ K1) (h : L' ≤ K1 * L) :
    L' ^ a ≤ K1 ^ (max a 0) * L ^ (max a 0) := by
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, ← Real.mul_rpow hK1 (by linarith)]
    exact Real.rpow_le_rpow (by linarith) h ha
  · rw [max_eq_right ha.le, Real.rpow_zero, Real.rpow_zero, one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL' ha.le
lemma ceil_cmp (C X X' K2 : ℝ) (hX : 0 < X) (hX' : 0 ≤ X') (hK2 : 0 ≤ K2) (h : X' ≤ K2 * X) :
    C * (⌈X'⌉₊ : ℝ) ≤ max C 0 * (K2 + 1) * (⌈X⌉₊ : ℝ) := by
  have hc1 : (⌈X'⌉₊ : ℝ) < X' + 1 := Nat.ceil_lt_add_one hX'
  have hc2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hc3 : (1 : ℝ) ≤ ⌈X⌉₊ := by
    have : 0 < ⌈X⌉₊ := Nat.ceil_pos.2 hX
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ⌈X'⌉₊ := Nat.cast_nonneg _
  have hm : C * (⌈X'⌉₊ : ℝ) ≤ max C 0 * (⌈X'⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hc0
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  have h2 : (⌈X'⌉₊ : ℝ) ≤ (K2 + 1) * (⌈X⌉₊ : ℝ) := by nlinarith
  calc C * (⌈X'⌉₊ : ℝ) ≤ max C 0 * (⌈X'⌉₊ : ℝ) := hm
    _ ≤ max C 0 * ((K2 + 1) * (⌈X⌉₊ : ℝ)) := mul_le_mul_of_nonneg_left h2 hm0
    _ = max C 0 * (K2 + 1) * (⌈X⌉₊ : ℝ) := by ring
lemma base_cmp (η η' Δ ε K a : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hε : 0 < ε) (hK : 1 ≤ K)
    (hη'lo : ε / K ≤ η') (hηη : η' ≤ η) :
    (η' / (Δ * (ε / K))) ^ a ≤ K ^ (max a 0) * (η / (Δ * ε)) ^ (max a 0) := by
  have hK0 : 0 < K := by linarith
  have hε' : 0 < ε / K := by positivity
  have hb : η' / (Δ * (ε / K)) = K * (η' / (Δ * ε)) := by field_simp
  have hη'0 : 0 < η' := lt_of_lt_of_le hε' hη'lo
  have hη0 : 0 < η := lt_of_lt_of_le hη'0 hηη
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, ← Real.mul_rpow (x := K) (y := η / (Δ * ε)) hK0.le (by positivity), hb]
    apply Real.rpow_le_rpow (by positivity)
    · apply mul_le_mul_of_nonneg_left _ hK0.le
      exact div_le_div_of_nonneg_right hηη (by positivity)
    · exact ha
  · rw [max_eq_right ha.le, Real.rpow_zero, Real.rpow_zero, one_mul]
    apply Real.rpow_le_one_of_one_le_of_nonpos _ ha.le
    rw [le_div_iff₀ (by positivity)]
    have : Δ * (ε / K) ≤ ε / K := by nlinarith
    linarith
lemma copies_final (Cm K3 K1a q q' La La' D two Cout : ℝ) (hCm : 0 ≤ Cm) (htwo : 0 ≤ two)
    (hq' : q' ≤ K3 * q) (hq'0 : 0 ≤ q') (hLa : La' ≤ K1a * La) (hLa'0 : 0 ≤ La') (hD : 0 ≤ D)
    (hq0 : 0 ≤ q) (hLa0 : 0 ≤ La) (hK3 : 0 ≤ K3) (hK1a : 0 ≤ K1a) (hCout : Cm * K3 * K1a ≤ Cout) :
    Cm * two * q' * La' * D ≤ Cout * two * q * La * D := by
  calc Cm * two * q' * La' * D ≤ Cm * two * (K3 * q) * (K1a * La) * D := by gcongr
    _ = (Cm * K3 * K1a) * two * q * La * D := by ring
    _ ≤ Cout * two * q * La * D := by gcongr
lemma density_eig_bounds {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) :
    sortedEig hρ.1.isHermitian 0 ≤ 1 ∧ 0 ≤ sortedEig hρ.1.isHermitian 1 := by
  set hH := hρ.1.isHermitian
  set f := hH.eigenvalues₀
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card (Bits n))) (β := Bits n) (Fintype.card_fin _)
  have hf : ∀ j, hH.eigenvalues (e j) = f j := by
    intro j; simp [Matrix.IsHermitian.eigenvalues, f, e]
  have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j) ▸ hρ.1.eigenvalues_nonneg (e j)
  have htr' : (1 : ℝ) = ∑ j, f j := by
    have := congrArg Complex.re hρ.2
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum] at this
    simp only [Complex.ofReal_re, Complex.one_re] at this
    rw [← this, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => hf j
  constructor
  · unfold sortedEig
    split_ifs with h
    · rw [htr']
      exact Finset.single_le_sum (fun j _ => hf0 j) (Finset.mem_univ _)
    · norm_num
  · unfold sortedEig
    split_ifs with h
    · exact hf0 _
    · exact le_rfl
end RSCaux
open RSCaux in
theorem rescaled_main :
    ∃ CM C₀ C a : ℝ, 1 ≤ C₀ ∧ ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (hρ : IsDensity ρ) (ψ : Bits n → ℂ) (ε δ : ℝ),
      let lam := sortedEig hρ.1.isHermitian 0
      let lam₂ := sortedEig hρ.1.isHermitian 1
      let Δ := lam - lam₂
      let η := max (1 - lam) ε
      let P := alg4 ch CM n Δ (max (1 - lam) (ε / C₀)) (ε / C₀) δ
      1 ≤ n → lam₂ < lam → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < ε → 0 < δ →
      P.copies ≤ ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
        (∀ (r : P.Rand) (y : P.Copy → Bits n),
          (P.runTime r y : ℝ) ≤
              C * ⌈(2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
            normSq2 (P.output r y).toVec = 1) ∧
        1 - δ ≤ P.prob ρ (fun r y => 1 - ε ≤ Complex.normSq (braket (P.output r y).toVec ψ)) := by
  obtain ⟨CM, C₀, C, a, h⟩ := quantum_one_pca_const
  set K := max C₀ 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set a' := max a 0 with ha'
  set K1 := 1 + Real.log K with hK1
  have hK1n : 0 ≤ K1 := by have := Real.log_nonneg hK; linarith
  set Cout := max C 0 * (K ^ 3 * K1 ^ a' + K * K ^ a' * K1 ^ a' + 1) with hCout
  refine ⟨CM, K, Cout, a', hK, ?_⟩
  intro ch n ρ hρ ψ ε δ lam lam₂ Δ η P hn hgap hψ heig hε hδ
  have hε' : 0 < ε / K := by positivity
  obtain ⟨hcop, hrun, hprob⟩ := h ch n ρ hρ ψ (ε / K) δ hn hgap hψ heig hε' hδ
  obtain ⟨hl1, hl2⟩ := density_eig_bounds ρ hρ
  have hΔ0 : 0 < Δ := by show 0 < lam - lam₂; linarith
  have hΔ1 : Δ ≤ 1 := by show lam - lam₂ ≤ 1; linarith
  have hη0 : 0 < η := lt_of_lt_of_le hε (le_max_right _ _)
  set η' := max (1 - lam) (ε / K) with hη'
  have hεK : ε / K ≤ ε := div_le_self hε.le hK
  have hη'0 : 0 < η' := lt_of_lt_of_le hε' (le_max_right _ _)
  have hηη : η' ≤ η := max_le_max le_rfl hεK
  have hD : 0 < confD δ := by
    unfold confD; apply Real.log_pos; have : 0 < 1 / δ := by positivity
    linarith
  obtain ⟨hL1, hL1', hLL⟩ := polylog_cmp n Δ η η' ε K hn hΔ0 hε hK hη'0 hηη
  set L := polylogL n Δ η ε with hL
  set L' := polylogL n Δ η' (ε / K) with hL'
  have hrp := rpow_cmp L L' K1 a hL1 hL1' hK1n hLL
  have hLa : 0 < L ^ a' := Real.rpow_pos_of_pos (by linarith) _
  have hK1a : 0 ≤ K1 ^ a' := Real.rpow_nonneg hK1n _
  have hKa : 0 < K ^ a' := Real.rpow_pos_of_pos hK0 _
  have hL'a : 0 ≤ L' ^ a := Real.rpow_nonneg (by linarith) _
  refine ⟨?_, ?_, ?_⟩
  · 
    refine le_trans hcop (Nat.ceil_mono ?_)
    have hfac : η' ^ 2 / (Δ ^ 3 * (ε / K) ^ 3) ≤ K ^ 3 * (η ^ 2 / (Δ ^ 3 * ε ^ 3)) := by
      rw [div_pow, show Δ ^ 3 * (ε ^ 3 / K ^ 3) = (Δ ^ 3 * ε ^ 3) / K ^ 3 by ring, div_div_eq_mul_div]
      rw [mul_div_assoc', mul_comm (K ^ 3) (η ^ 2)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : η' ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hη'0.le hηη 2
      nlinarith [pow_pos hK0 3]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hq0 : 0 ≤ η' ^ 2 / (Δ ^ 3 * (ε / K) ^ 3) := by positivity
    have hq : 0 ≤ η ^ 2 / (Δ ^ 3 * ε ^ 3) := by positivity
    have hstep : C * 2 ^ n * η' ^ 2 / (Δ ^ 3 * (ε / K) ^ 3) * L' ^ a * confD δ ≤
        max C 0 * 2 ^ n * (η' ^ 2 / (Δ ^ 3 * (ε / K) ^ 3)) * L' ^ a * confD δ := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ hD.le
      apply mul_le_mul_of_nonneg_right _ hL'a
      apply mul_le_mul_of_nonneg_right _ hq0
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) h2n.le
    refine hstep.trans ?_
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    rw [show Cout * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * L ^ a' * confD δ =
      Cout * 2 ^ n * (η ^ 2 / (Δ ^ 3 * ε ^ 3)) * L ^ a' * confD δ by ring]
    apply copies_final _ (K ^ 3) (K1 ^ a') _ _ _ _ _ _ _ hC0 h2n.le hfac hq0 hrp hL'a hD.le hq hLa.le
      (by positivity) hK1a
    rw [hCout]
    have : 0 ≤ K * K ^ a' * K1 ^ a' + 1 := by positivity
    nlinarith
  · intro r y
    obtain ⟨hr1, hr2⟩ := hrun r y
    refine ⟨le_trans hr1 ?_, hr2⟩
    have hbase := base_cmp η η' Δ ε K a hΔ0 hΔ1 hε hK (le_max_right _ _) hηη
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hX : 0 < (2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a' * L ^ a' * confD δ := by
      have : 0 < (η / (Δ * ε)) ^ a' := Real.rpow_pos_of_pos (by positivity) _
      positivity
    have hb0 : 0 ≤ (η' / (Δ * (ε / K))) ^ a := Real.rpow_nonneg (by positivity) _
    have hX' : 0 ≤ (2 : ℝ) ^ n / (ε / K) * (η' / (Δ * (ε / K))) ^ a * L' ^ a * confD δ := by
      positivity
    have hcmp : (2 : ℝ) ^ n / (ε / K) * (η' / (Δ * (ε / K))) ^ a * L' ^ a * confD δ ≤
        (K * K ^ a' * K1 ^ a') * ((2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a' * L ^ a' * confD δ) := by
      have e : (2 : ℝ) ^ n / (ε / K) = K * (2 ^ n / ε) := by field_simp
      rw [e]
      have hr0 : 0 ≤ (η / (Δ * ε)) ^ a' := Real.rpow_nonneg (by positivity) _
      calc K * (2 ^ n / ε) * (η' / (Δ * (ε / K))) ^ a * L' ^ a * confD δ
          ≤ K * (2 ^ n / ε) * (K ^ a' * (η / (Δ * ε)) ^ a') * (K1 ^ a' * L ^ a') * confD δ := by
            gcongr
        _ = (K * K ^ a' * K1 ^ a') * ((2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a' * L ^ a' * confD δ) := by
            ring
    have := ceil_cmp C _ _ (K * K ^ a' * K1 ^ a') hX hX' (by positivity) hcmp
    refine this.trans ?_
    rw [hCout]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    have : 0 ≤ K ^ 3 * K1 ^ a' := by positivity
    linarith
  · refine le_trans hprob (prob_mono _ hρ.1 _ _ ?_)
    intro r y hy
    have : C₀ * (ε / K) ≤ ε := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ hK0]
      have : C₀ ≤ K := le_max_left _ _
      nlinarith
    linarith
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA in
open scoped ComplexOrder in
theorem solution :
    ∃ CM C₀ C a : ℝ, 1 ≤ C₀ ∧ ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (hρ : IsDensity ρ) (ψ : Bits n → ℂ) (ε δ : ℝ),
      let lam := sortedEig hρ.1.isHermitian 0
      let lam₂ := sortedEig hρ.1.isHermitian 1
      let Δ := lam - lam₂
      let η := max (1 - lam) ε
      let P := alg4 ch CM n Δ (max (1 - lam) (ε / C₀)) (ε / C₀) δ
      1 ≤ n → lam₂ < lam → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 0 < ε → 0 < δ →
      P.copies ≤ ⌈C * 2 ^ n * η ^ 2 / (Δ ^ 3 * ε ^ 3) * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
        (∀ (r : P.Rand) (y : P.Copy → Bits n),
          (P.runTime r y : ℝ) ≤
              C * ⌈(2 : ℝ) ^ n / ε * (η / (Δ * ε)) ^ a * polylogL n Δ η ε ^ a * confD δ⌉₊ ∧
            normSq2 (P.output r y).toVec = 1) ∧
        1 - δ ≤ P.prob ρ (fun r y => 1 - ε ≤ Complex.normSq (braket (P.output r y).toVec ψ)) :=
  QuantumOnePCA369.PauliPCA.rescaled_main
