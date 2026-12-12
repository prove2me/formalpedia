-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.decremental_expander_sparsification
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T02:16:36.979662+00:00
-- url     : https://prove2.me/submissions/65df6007-0ed3-4910-bc0a-9dcf5fe0e371
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_4a.hex_8b.Def_AdaptiveRefresh_Main_ExpanderPhaseExecution
import Theorems.hex_74.hex_62.Thm_AdaptiveRefresh_Main_Reduction_expander_phase_degree_floor
import Theorems.hex_88.hex_f4.Thm_AdaptiveRefresh_Main_Reduction_spectralApprox_of_additive_on_expander
import Theorems.hex_b6.hex_c9.Thm_AdaptiveRefresh_Main_Reduction_phased_additive_expander_execution

set_option autoImplicit false
open Matrix MeasureTheory SpectralSparsify.Sampling WeightedSpectralSketch.LowerBound
open scoped BigOperators

namespace AdaptiveRefresh.Main.Reduction

private theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

theorem expanderLogScale_bounds (m : ℕ) :
    logCapacity m ≤ 2 + ((max 2 m).log2 : ℝ) ∧
    2 + ((max 2 m).log2 : ℝ) ≤ 3 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hPow : (M : ℝ) ≤ 2 ^ (M.log2 + 1) := by
    exact_mod_cast (show M ≤ 2 ^ (M.log2 + 1) by
      rw [Nat.log2_eq_log_two]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le)
  have hLog := Real.log_le_log hM₀ hPow
  rw [Real.log_pow] at hLog
  have hUpper := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ ((M.log2 + 1 : ℕ) : ℝ) by positivity)
  push_cast at hLog hUpper
  have hBits := capacity_bits_le_log m
  change 1 + Real.log (M : ℝ) ≤ 2 + (M.log2 : ℝ) ∧
    2 + (M.log2 : ℝ) ≤ 3 * (1 + Real.log (M : ℝ))
  change 1 + (M.log2 : ℝ) ≤ 2 * (1 + Real.log (M : ℝ)) at hBits
  constructor <;> linarith [Real.log_nonneg hM₁]

theorem phaseAccuracy_bounds {D q m : ℕ} {K R scale eps : ℝ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hD : 4 * K ^ 2 * R ^ 2 ≤ (D : ℝ))
    (hScale : logCapacity m ≤ scale) (heps : 0 < eps) :
    0 < phaseAccuracy D q scale eps ∧
      phaseAccuracy D q scale eps ≤ eps ∧
      phaseAccuracy D q scale eps ≤
        eps * ((K * logCapacity m ^ 4)⁻¹ ^ 2 / (4 * (R * logCapacity m ^ q) ^ 2)) := by
  let L := logCapacity m
  have hL : 1 ≤ L := by
    unfold L logCapacity
    have hM : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    linarith [Real.log_nonneg hM]
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hS : 1 ≤ scale := hL.trans hScale
  have hCoeff : 1 ≤ 4 * K ^ 2 * R ^ 2 := by
    have hA : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have hB : 1 ≤ R ^ 2 := one_le_pow₀ hR
    calc
      _ ≤ K ^ 2 * R ^ 2 := one_le_mul_of_one_le_of_one_le hA hB
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg R)]
  have hLarge : 1 ≤ (D : ℝ) * scale ^ (8 + 2 * q) :=
    one_le_mul_of_one_le_of_one_le (hCoeff.trans hD) (one_le_pow₀ hS)
  have hDenom : 4 * K ^ 2 * R ^ 2 * L ^ (8 + 2 * q) ≤ (D : ℝ) * scale ^ (8 + 2 * q) :=
    mul_le_mul hD (pow_le_pow_left₀ hL₀.le hScale _) (pow_nonneg hL₀.le _) (by positivity)
  have hSmallPositive : 0 < 4 * K ^ 2 * R ^ 2 * L ^ (8 + 2 * q) := by positivity
  unfold phaseAccuracy
  refine ⟨div_pos heps (zero_lt_one.trans_le hLarge), div_le_self heps.le hLarge, ?_⟩
  change eps / _ ≤ eps * ((K * L ^ 4)⁻¹ ^ 2 / (4 * (R * L ^ q) ^ 2))
  calc
    _ ≤ eps / (4 * K ^ 2 * R ^ 2 * L ^ (8 + 2 * q)) :=
      div_le_div_of_nonneg_left heps.le hSmallPositive hDenom
    _ = _ := by
      rw [pow_add, pow_mul]
      field_simp
      ring

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma pairWeights_diag_of (n : ℕ) (G : Graph) (hdiag : ∀ e ∈ G, e.u ≠ e.v) (u : Fin n) :
    pairWeights n G u u = 0 := by
  simp only [pairWeights]
  have hzero : ∀ e ∈ G,
      (if (e.u = u.val ∧ e.v = u.val) ∨ (e.v = u.val ∧ e.u = u.val) then e.weight else 0) = 0 := by
    intro e he
    have hne := hdiag e he
    split_ifs with h
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h2.trans h1.symm)
    · rfl
  rw [List.map_congr_left hzero]
  simp

private lemma pairWeight_slotWeights_eq (n : ℕ) (G : Graph) (hG : ValidGraph n G) :
    pairWeight (slotWeights n G) = pairWeights n G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    simp [pairWeight, pairWeights_diag_of n G (fun e he => (hG.2 e he).2.2.1)]
  · simp [pairWeight, huv, slotWeights]

private lemma lapMat_isSymm {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, w u v = w v u) :
    (lapMat w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, lapMat, degMat, adjMat, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, hw u v]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

private lemma dotProduct_lapMat_mulVec_eq_lapForm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : Fin n → ℝ) :
    x ⬝ᵥ (lapMat w *ᵥ x) = lapForm w x := by
  have hL : x ⬝ᵥ (lapMat w *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (w u v * x u ^ 2 - w u v * x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, degMat, adjMat, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, wDegree]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdiag : (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) =
        (∑ v : Fin n, w u v) * x u := by
      simp [Finset.sum_ite_eq]
    have hsplit : (∑ v : Fin n, ((if u = v then ∑ z : Fin n, w u z else 0) - w u v) * x v) =
        (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) -
          ∑ v : Fin n, w u v * x v := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw u v]
  have hR : lapForm w x =
      (1 / 2) * ((∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * x u * x v) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) := by
    simp only [lapForm]
    congr 1
    have hexp : ∀ u v : Fin n, w u v * (x u - x v) ^ 2 =
        w u v * x u ^ 2 - 2 * (w u v * x u * x v) + w u v * x v ^ 2 := fun u v => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hL, hR, hswap]
  simp only [Finset.sum_sub_distrib]
  ring

noncomputable def weightedEnergy (n : ℕ) (G : Graph) (x : Fin n → ℝ) : ℝ :=
  lapForm (pairWeights n G) x

private theorem spectralApprox_iff_energy {n : ℕ} {ε : ℝ} {G H : Graph}
    (hG : ValidGraph n G) :
    SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
      (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
      weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x := by
  unfold SpectralApprox IsSpectralApprox
  have hs : (lapMat (pairWeights n H)).IsSymm := lapMat_isSymm _ (pairWeights_symm n H)
  simp only [hs, true_and, laplacian, laplacianForm, pairWeight_slotWeights_eq n G hG,
    dotProduct_lapMat_mulVec_eq_lapForm _ (pairWeights_symm n H), weightedEnergy]

private theorem pairWeights_nonneg_of_valid {n : ℕ} {G : Graph} (hG : ValidGraph n G)
    (u v : Fin n) : 0 ≤ pairWeights n G u v := by
  unfold pairWeights
  refine List.sum_nonneg fun w hw => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  split
  · exact (hG.2 e he).2.2.2.le
  · exact le_rfl

private theorem spectralApprox_of_permutation {n : ℕ} {G H : Graph} {eps : ℝ}
    (heps : 0 ≤ eps) (hG : ValidGraph n G) (hPerm : H.Perm G) : SpectralApprox n eps G H := by
  rw [spectralApprox_iff_energy hG]
  have hWeights : pairWeights n H = pairWeights n G := by
    funext u v
    unfold pairWeights
    exact (hPerm.map _).sum_eq
  rw [show weightedEnergy n H = weightedEnergy n G by unfold weightedEnergy; rw [hWeights]]
  intro x
  have hEnergy : 0 ≤ weightedEnergy n G x := by
    unfold weightedEnergy lapForm
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (pairWeights_nonneg_of_valid hG u v) (sq_nonneg _))
  constructor
  · calc
      _ ≤ 1 * weightedEnergy n G x := mul_le_mul_of_nonneg_right (by linarith) hEnergy
      _ = _ := one_mul _
  · calc
      _ = 1 * weightedEnergy n G x := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hEnergy

theorem expander_phase_spectralApprox {n : ℕ} {G₀ G H : Graph} {φ rho eta eps : ℝ}
    (hφ : 0 ≤ φ) (hrho : 0 < rho) (heps : 0 ≤ eps)
    (hG₀ : ValidGraph n G₀) (hG : ValidGraph n G)
    (hBirth : ExpanderInputs n φ rho G₀) (hCurrent : ExpanderInputs n φ rho G)
    (hSublist : G.Sublist G₀) (hRetain : G₀.length ≤ 2 * G.length)
    (hH : ReweightedSubgraph n G H) (hDelta : 0 ≤ initialMaxDegree n G₀)
    (hScale : eta ≤ eps * (φ ^ 2 / (4 * rho ^ 2)))
    (hErr : opNorm (laplacian n H - laplacian n G) ≤ eta * initialMaxDegree n G₀) :
    SpectralApprox n eps G H := by
  refine spectralApprox_of_additive_on_expander hφ heps hG hH hCurrent.2.1
    (expander_phase_degree_floor hrho hG₀ hG hBirth hCurrent hSublist hRetain) ?_
  refine hErr.trans ((mul_le_mul_of_nonneg_right hScale hDelta).trans_eq ?_)
  ring

theorem expanderPhaseFrame_relative {n : ℕ} {phi rho eta eps : ℝ} {frame : Snapshot}
    (hPhi : 0 ≤ phi) (hRho : 0 < rho) (hEps : 0 ≤ eps)
    (hEta : eta ≤ eps * (phi ^ 2 / (4 * rho ^ 2)))
    (hSub : ReweightedSubgraph n frame.G frame.H)
    (hFrame : ExpanderPhaseFrame n phi rho eta frame) : SpectralApprox n eps frame.G frame.H := by
  obtain ⟨hG, hExact | hPhase⟩ := hFrame
  · exact spectralApprox_of_permutation hEps hG hExact
  · obtain ⟨birth, hBirthValid, hBirth, hLive, hDeaths, hRetain, hDelta, hErr⟩ := hPhase
    exact expander_phase_spectralApprox hPhi hRho hEps hBirthValid hG hBirth hLive
      hDeaths hRetain hSub hDelta hEta hErr

theorem successfulOnInputs_of_expanderPhases {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {eps phi rho eta : ℝ} {G : Graph} {S : Strategy} {tape : ℕ → ℝ}
    (hPhi : 0 ≤ phi) (hRho : 0 < rho) (hEps : 0 ≤ eps)
    (hEta : eta ≤ eps * (phi ^ 2 / (4 * rho ^ 2)))
    (hRun : SuccessfulExpanderPhases P B n m T eps phi rho eta G S tape) :
    SuccessfulOnInputs P B n m 0 T eps G true S (ExpanderInputs n phi rho) tape := by
  obtain ⟨k, hStop, first, rest, hOut, hInit, hFrames⟩ := hRun
  refine ⟨k, hStop, first, rest, hOut, hInit, ?_⟩
  intro j o ho
  obtain ⟨hSub, hFrame, hSize, hCost⟩ := hFrames j o ho
  exact ⟨hSub, expanderPhaseFrame_relative hPhi hRho hEps hEta hSub hFrame, hSize, hCost⟩

theorem decrementalExpanderSparsification_of_phasedAdditiveExecution
    (hExecution : PhasedAdditiveExecution) : DecrementalExpanderSparsification := by
  intro h c K R q hc hK hR
  obtain ⟨D, P, B, hD, hBounds, hRun⟩ := hExecution h c K R q hc hK hR
  refine ⟨P, B, hBounds, ?_⟩
  intro n m T eps G S
  dsimp only
  intro hEps hSmall hValid hCap hExpander hHorizon hMeasurable
  have hL : 1 ≤ logCapacity m := by
    unfold logCapacity
    have hM : (1 : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
    linarith [Real.log_nonneg hM]
  have hL₀ : 0 < logCapacity m := zero_lt_one.trans_le hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hPhase := hRun n m T eps G S hEps hSmall hValid hCap hExpander hHorizon hMeasurable
  refine hPhase.trans (measure_mono ?_)
  intro omega hOmega
  have hEta := (phaseAccuracy_bounds (D := D) (q := q) hK hR hD
    (expanderLogScale_bounds m).1 hEps).2.2
  exact successfulOnInputs_of_expanderPhases (by positivity) (by positivity) hEps.le hEta hOmega

theorem _root_.solution : DecrementalExpanderSparsification :=
  decrementalExpanderSparsification_of_phasedAdditiveExecution phased_additive_expander_execution

end AdaptiveRefresh.Main.Reduction
