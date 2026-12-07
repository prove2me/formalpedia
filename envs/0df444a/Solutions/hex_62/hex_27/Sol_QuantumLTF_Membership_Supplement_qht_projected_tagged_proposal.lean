-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_projected_tagged_proposal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T15:21:00.23242+00:00
-- url     : https://prove2.me/submissions/acc8978c-3ce2-40e1-b4e6-320f8e345fb6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Theorems.hex_85.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_scalar_sample_norm_error
import Theorems.hex_6e.hex_3a.Thm_QuantumLTF_Membership_Supplement_qht_filter_linear_combination

import Theorems.hex_c3.hex_f7.Thm_QuantumLTF_Membership_Supplement_qht_compile_degree_filter
import Theorems.hex_a6.hex_a0.Thm_QuantumLTF_Membership_Supplement_qht_finite_band_proposal

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem grid_lower (D q : ℕ) (hD : 1 ≤ D) (G δ : ℝ) (hG : 0 ≤ G)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q) :
    G/δ ≤ (2:ℝ)^q ∧ G*(D:ℝ) ≤ (2:ℝ)^q := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hu : (1:ℝ) ≤ 1/δ := (le_div_iff₀ hδ).2 (by simpa using hδ')
  have hp := Real.one_le_rpow hd (by norm_num : (0:ℝ) ≤ 9/4)
  have dp : (D:ℝ) ≤ (D:ℝ)^(9/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (D:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have up : 1/δ ≤ (1/δ)^(13/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (1/δ)]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  constructor
  · have H : G*1*(1/δ) ≤ G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by gcongr
    simpa [div_eq_mul_inv] using H.trans h
  · have H : G*(D:ℝ)*1 ≤ G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by
      gcongr
      exact hu.trans up
    simpa using H.trans h

private theorem count_le_two_pow (q : ℕ) : q ≤ 2^q := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos q
    omega

private theorem cubic_exp_error (B c R G δ : ℝ) (hB : 0 < B) (hc : 0 < c) (hR : 0 ≤ R)
    (hδ : 0 < δ) {q L : ℕ} (hL : L ≤ 2^q) (hM : G/δ ≤ (2:ℝ)^q) (hG : 0 < G) :
    Real.sqrt (L:ℝ)*R*((q:ℝ)*B*Real.exp (-c*(2:ℝ)^q)) ≤ (6*R*B/c^3/G)*δ := by
  let M := (2:ℝ)^q
  have hM₀ : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; exact one_le_pow₀ (by norm_num)
  have hq : (q:ℝ) ≤ M := by
    have H := count_le_two_pow q
    dsimp [M]; exact_mod_cast H
  have hL' : (L:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hL
  have hs : Real.sqrt (L:ℝ) ≤ M := by
    refine (Real.sqrt_le_sqrt hL').trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨hM₀.le,by nlinarith⟩
  have he := Real.pow_div_factorial_le_exp (c*M) (show 0 ≤ c*M by positivity) 3
  norm_num [Nat.factorial] at he
  have hex : Real.exp (-c*M) ≤ 6/(c*M)^3 := by
    rw [neg_mul,Real.exp_neg]
    have he' : (c*M)^3 ≤ 6*Real.exp (c*M) := by
      simpa only [mul_comm (Real.exp (c*M)) (6:ℝ)] using (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp he
    have H := mul_le_mul_of_nonneg_right he' (inv_nonneg.mpr (Real.exp_pos (c*M)).le)
    rw [mul_assoc,mul_inv_cancel₀ (Real.exp_pos (c*M)).ne',mul_one] at H
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using H)
  calc
    _ ≤ M*R*(M*B*(6/(c*M)^3)) := by gcongr
    _ = (6*R*B/c^3)/M := by field_simp [hc.ne',hM₀.ne'] <;> ring
    _ ≤ (6*R*B/c^3)/(G/δ) := by gcongr
    _ = _ := by field_simp [hG.ne',hδ.ne'] <;> ring

private theorem norm_lower {D q : ℕ} (hq : 0 < q) (hD : 1 ≤ D) (k : Fin D)
    (G : ℝ) (hG : 8*(64*Real.pi+16/Real.pi) ≤ G)
    (hM : G*(D:ℝ) ≤ (2:ℝ)^q) :
    (1/2:ℝ) ≤ ‖discreteHermiteKet q k‖ := by
  let N := ‖discreteHermiteKet q k‖
  let M := (2:ℝ)^q
  let C := (64*Real.pi+16/Real.pi)
  have hm : 0 < M := by dsimp [M]; positivity
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hk : (k.val:ℝ)+2 ≤ 2*(D:ℝ) := by exact_mod_cast (show k.val+2 ≤ 2*D by omega)
  have he := qht_scalar_sample_norm_error q (k:ℕ) hq
  change |N^2-1| ≤ C*((k.val:ℝ)+2)/M at he
  have h : C*((k.val:ℝ)+2)/M ≤ 1/4 := by
    apply (div_le_iff₀ hm).2
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have H := mul_le_mul_of_nonneg_left hk hC
    have H' := mul_le_mul_of_nonneg_right hG (show (0:ℝ) ≤ D by positivity)
    change 8*C*(D:ℝ) ≤ G*(D:ℝ) at H'
    change G*(D:ℝ) ≤ M at hM
    nlinarith
  have hl := (neg_abs_le (N^2-1)).trans' (neg_le_neg (he.trans h))
  have hn : 0 ≤ N := norm_nonneg _
  by_contra! hsmall
  change N < 1/2 at hsmall
  nlinarith

theorem oscillator_filtered_proposal_estimate {B c R b : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hR : 0 < R) (hb : 0 < b) :
    ∃ G : ℝ, 0 < G ∧
      ∀ D q L : ℕ, 2 ≤ D → ∀ hDL : D ≤ L, L ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      G*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
      ∀ (T : EuclideanSpace ℂ (Qubits q) →L[ℂ] EuclideanSpace ℂ (Qubits q)),
      (∀ v, ‖T v‖ ≤ ‖v‖) →
      ∀ (x : EuclideanSpace ℂ (Qubits q)) (k : Fin D)
        (a : EuclideanSpace ℂ (Fin L)) (α : ℝ),
        ‖x‖ ≤ 1 → ‖a‖ ≤ R → 2*b ≤ α → a (Fin.castLE hDL k) = (α:ℂ) →
        ‖x-∑ j : Fin L, a j • discreteHermiteKet q j‖ ≤ b*δ/128 →
        (∀ j : Fin L, ‖T (discreteHermiteKet q j) -
          (if j = Fin.castLE hDL k then discreteHermiteKet q k else 0)‖ ≤
          (q:ℝ)*B*Real.exp (-c*(2:ℝ)^q)) →
        ∃ (v : EuclideanSpace ℂ (Qubits q)) (s : ℝ), b ≤ s ∧ ‖v‖ = 1 ∧
          discreteHermiteKet q k = ((‖discreteHermiteKet q k‖:ℝ):ℂ) • v ∧
          ‖T x‖ ≤ 1 ∧ ‖T x-(s:ℂ) • v‖ ≤ b*δ/64 := by
  let G := max (8*(64*Real.pi+16/Real.pi)) (128*(6*R*B/c^3)/b)
  have hg1 : 8*(64*Real.pi+16/Real.pi) ≤ G := le_max_left _ _
  have hg2 : 128*(6*R*B/c^3)/b ≤ G := le_max_right _ _
  have hG : 0 < G := (show 0 < 8*(64*Real.pi+16/Real.pi) by positivity).trans_le hg1
  refine ⟨G,hG,?_⟩
  intro D q L hD hDL hL δ hδ hδ₁ hgrid T hT x k a α hx ha hα he happrox hU
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hL
    omega
  obtain ⟨hMδ,hMD⟩ := grid_lower D q (by omega) G δ hG.le hδ (by linarith) hgrid
  have hnorm := norm_lower hq (by omega) k G hg1 hMD
  let ψ := discreteHermiteKet q k
  have hψ : 0 < ‖ψ‖ := (by norm_num : (0:ℝ) < 1/2).trans_le hnorm
  let v := (‖ψ‖:ℂ)⁻¹ • ψ
  let s := α*‖ψ‖
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hψ,inv_mul_cancel₀ hψ.ne']
  have hrepr : ψ = (Complex.ofReal ‖ψ‖) • v := by
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hψ.ne') ψ).symm
  have hs : b ≤ s := by
    unfold s
    have H := mul_le_mul hα hnorm (by norm_num : (0:ℝ) ≤ 1/2) (show 0 ≤ α by linarith)
    linarith
  refine ⟨v,s,hs,hv,hrepr,(hT x).trans hx,?_⟩
  have hsrepr : (s:ℂ) • v = (α:ℂ) • ψ := by
    unfold s
    change (Complex.ofReal (α*‖ψ‖)) • v = (Complex.ofReal α) • ψ
    rw [Complex.ofReal_mul,← smul_smul,← hrepr]
  rw [hsrepr,← he]
  have H := qht_filter_linear_combination T hT (fun j : Fin L => discreteHermiteKet q j)
    x ψ (Fin.castLE hDL k) a (by positivity) happrox hU
  have HE := cubic_exp_error B c R G δ hB hc hR.le hδ hL hMδ hG
  have Hd : (6*R*B/c^3/G)*δ ≤ b*δ/128 := by
    have h : 6*R*B/c^3/G ≤ b/128 := by
      apply (div_le_iff₀ hG).2
      have hh := (div_le_iff₀ hb).mp hg2
      linarith
    linarith [mul_le_mul_of_nonneg_right h hδ.le]
  have HH : Real.sqrt (L:ℝ)*‖a‖*((q:ℝ)*B*Real.exp (-c*(2:ℝ)^q)) ≤ b*δ/128 :=
    (show _ ≤ Real.sqrt (L:ℝ)*R*((q:ℝ)*B*Real.exp (-c*(2:ℝ)^q)) by gcongr).trans (HE.trans Hd)
  linarith

theorem solution :
    ∃ Cg Cp b : ℝ, 0 < Cg ∧ 0 < Cp ∧ 0 < b ∧ b < 1 ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (A : Circuit gates12 (q+(q+a))),
          qhtPreservesTag A ∧
          ((A.size+2*q+a+1 : ℕ):ℝ) ≤ Cp*Real.log ((2:ℝ)^q)^3 ∧
          ∀ k : Fin D,
            ∃ (v : EuclideanSpace ℂ (Qubits q)) (s : ℝ),
              b ≤ s ∧ ‖v‖ = 1 ∧
              discreteHermiteKet q k = ((‖discreteHermiteKet q k‖:ℝ):ℂ) • v ∧
              ‖qhtGoodSamples A k‖ ≤ 1 ∧
              ‖qhtGoodSamples A k-(s:ℂ) • v‖ ≤ b*δ/64 := by
  classical
  obtain ⟨G₁,C,b,R,hG₁,hC,hb,hb₁,hR,hPrep⟩ := qht_finite_band_proposal
  obtain ⟨B,c,hB,hc,hCompiler⟩ := qht_compile_degree_filter
  obtain ⟨G₂,hG₂,hFilter⟩ := oscillator_filtered_proposal_estimate hB hc hR hb
  let G := max G₁ G₂
  let ell := Real.log 2
  have hell : 0 < ell := Real.log_pos (by norm_num)
  let Cp := C+83/ell^3
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  refine ⟨G,Cp,b,hG₁.trans_le (le_max_left _ _),hCp,hb,hb₁,?_⟩
  intro D q hD hDq δ hδ hδ₁ hlog hgrid
  have hq : 0 < q := by
    by_contra! h
    have H : q = 0 := by omega
    rw [H,pow_zero] at hDq
    omega
  have hg (g : ℝ) (h : g ≤ G) :
      g*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)).trans hgrid
  obtain ⟨L,a,A,hDL,hL,hLM,hA,hAs,hK⟩ :=
    hPrep D q hD hDq δ hδ hδ₁ hlog (hg G₁ (le_max_left _ _))
  obtain ⟨P,hP,hPt,hT⟩ := hCompiler q a hq A hA
  refine ⟨q+a,P,hPt,?_,?_⟩
  · have Hq : q ≤ q^3 := by
      have hh : 1 ≤ q := by omega
      nlinarith [Nat.mul_le_mul_right q hh,Nat.mul_le_mul_right (q^2) hh]
    have H : P.size+2*q+(q+a)+1 ≤ A.size+2*q+a+1+83*q^3 := by omega
    have hlogq : Real.log ((2:ℝ)^q) = (q:ℝ)*ell := by rw [Real.log_pow]
    calc
      _ ≤ ((A.size+2*q+a+1 : ℕ):ℝ)+83*(q:ℝ)^3 := by exact_mod_cast H
      _ ≤ C*Real.log ((2:ℝ)^q)^3+83*(q:ℝ)^3 := add_le_add_left hAs _
      _ = Cp*Real.log ((2:ℝ)^q)^3 := by
        rw [hlogq]
        dsimp [Cp]
        field_simp [hell.ne'] <;> ring
  · intro k
    obtain ⟨coeff,α,hx,hcoeff,hα,he,happrox⟩ := hK k
    obtain ⟨T,ht,htP,htBand⟩ := hT k (k.isLt.trans_le hDq)
    have hU (j : Fin L) :
        ‖T (discreteHermiteKet q j) -
          (if j = Fin.castLE hDL k then discreteHermiteKet q k else 0)‖ ≤
          (q:ℝ)*B*Real.exp (-c*(2:ℝ)^q) := by
      have hj' : (j.val:ℝ) ≤ (L:ℝ) := by exact_mod_cast j.isLt.le
      have h := htBand j (j.isLt.trans_le hL) (hj'.trans hLM)
      by_cases hj : j = Fin.castLE hDL k
      · have hk' : (j:ℕ) = (k:ℕ) := congrArg Fin.val hj
        rw [if_pos hj]
        simpa [hk'] using h
      · have hk' : (j:ℕ) ≠ (k:ℕ) := fun H => hj (Fin.ext H)
        rw [if_neg hj]
        simpa [hk'] using h
    obtain ⟨v,s,hs,hv,hv',hy,hy'⟩ := hFilter D q L hD hDL hL δ hδ hδ₁
      (hg G₂ (le_max_right _ _)) T ht (qhtGoodSamples A k) k coeff α hx hcoeff hα he happrox hU
    refine ⟨v,s,hs,hv,hv',?_,?_⟩
    · simpa only [htP] using hy
    · simpa only [htP] using hy'
