-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:12:57.559209+00:00
-- url     : https://prove2.me/submissions/116caebb-aab0-42d5-86aa-b7e04585b2ab

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_ae.hex_86.Def_IncentiveFinNet_Supplement_sharedSetting

open Matrix

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Theorem 7**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, §3.2, p.19 (restated and proved
in A.13, pp.48–49): "Suppose `Σ_i = Σ` for all firms, and let `M` be the matrix of expected
returns.
1. Change in beliefs about expected returns: Let `Σ` have the eigendecomposition `Σ = VΛVᵀ`. Then
for `i, j, k, ℓ ∈ [n]`, `∂W_ij/∂M_kℓ = 1/(2√(γ_iγ_jγ_kγ_ℓ)) Σ_{s,t∈[n]}
(V_isV_ksV_jtV_ℓt + V_isV_ℓsV_jtV_kt)/(λ_s + λ_t)` (3). In particular, `W_ij` is monotonically
increasing with respect to `M_ij`.
2. Risk scaling: If the covariance `Σ` changes to `cΣ` (`c > 0`), then `W` changes to `(1/c)W`.
3. Increase in perceived risk: Suppose `γ_i = γ` for all `i`, and the covariance `Σ` increases to
`Σ′ ≻ Σ`. Let `W` and `W′` be the stable points under `Σ` and `Σ′` respectively. Then,
`tr(Mᵀ(W′ − W)) < 0`."

Stated in the setting `sharedSetting M Σ γ` (shared `Σ`, all edges allowed), for every `Σ ≻ 0`
and `γ > 0`:
1. (a) for every orthogonal `V` and real `λ` with `Γ^{−1/2}ΣΓ^{−1/2} V = V diag(λ)` and every
   choice `W(·)` of a stable network for each `M`, the derivative of `h ↦ W(M + h e_k e_ℓᵀ)_ij` at
   `0` is (3); (b) `h ↦ W(M + h e_i e_jᵀ)_ij` is strictly increasing;
2. for every `c > 0` and stable `(W, P)` under `Σ`, `(1/c)W` is a stable network under `cΣ` and
   every stable network under `cΣ` equals `(1/c)W`;
3. if `γ_i = γ` for all `i`, `Σ′ − Σ ≻ 0` and `M + Mᵀ ≠ 0`, then `tr(Mᵀ(W′ − W)) < 0` for all
   stable networks `W` under `Σ` and `W′` under `Σ′`.

**Formalization Note**
* Part 1 uses the eigendecomposition of `Γ^{−1/2}ΣΓ^{−1/2}`, as the proof does (A.13, p.48: "Let
  `(λ_i, v_i)` denote the `i`th eigenvalue and eigenvector of `Γ^{−1/2}ΣΓ^{−1/2}`, and let
  `V_ij = e_iᵀv_j`"), not that of `Σ`. With the printed `Σ = VΛVᵀ`, (3) is false unless `Γ = I`:
  for `n = 1`, `Σ = (1)`, `γ = 2`, the stable network is `W = M/4`, so `∂W/∂M = 1/4`, while (3)
  with `V = (1)`, `λ = 1` gives `1/8`.
* Part 3 adds `M + Mᵀ ≠ 0`: for `M + Mᵀ = 0` both stable networks are `0` and the trace is `0`.
* The theorem is read in Corollary 2's setting (all edges allowed): the proof invokes Corollary A.4
  (= Corollary 2) for every part.
* "Monotonically increasing" is stated as `StrictMono`. `e_k e_ℓᵀ` is
  `vecMulVec (Pi.single k 1) (Pi.single ℓ 1)`; `Σ′ ≻ Σ` is `(Σ′ − Σ).PosDef`. -/
theorem solution {n : ℕ} (Sig : Matrix (Fin n) (Fin n) ℝ) (γ : Fin n → ℝ) (hγ : ∀ i, 0 < γ i)
    (hSig : Sig.PosDef) :
    (∀ (lam : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      Vᵀ * V = 1 → (GamInvSqrt γ * Sig * GamInvSqrt γ) * V = V * Matrix.diagonal lam →
      ∀ Wf : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ M', ∃ P, Stable (sharedSetting M' Sig γ hγ hSig) (Wf M') P) →
        ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n),
          HasDerivAt
            (fun h : ℝ => Wf (M + h • vecMulVec (Pi.single k 1) (Pi.single l 1)) i j)
            (1 / (2 * Real.sqrt (γ i * γ j * γ k * γ l)) *
              ∑ s, ∑ t, (V i s * V k s * V j t * V l t + V i s * V l s * V j t * V k t) /
                (lam s + lam t)) 0) ∧
    (∀ Wf : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ M', ∃ P, Stable (sharedSetting M' Sig γ hγ hSig) (Wf M') P) →
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
        StrictMono (fun h : ℝ => Wf (M + h • vecMulVec (Pi.single i 1) (Pi.single j 1)) i j)) ∧
    (∀ (c : ℝ) (Sig' : Matrix (Fin n) (Fin n) ℝ) (hSig' : Sig'.PosDef), 0 < c → Sig' = c • Sig →
      ∀ M W P : Matrix (Fin n) (Fin n) ℝ, Stable (sharedSetting M Sig γ hγ hSig) W P →
        (∃ P', Stable (sharedSetting M Sig' γ hγ hSig') (c⁻¹ • W) P') ∧
        ∀ W' P' : Matrix (Fin n) (Fin n) ℝ, Stable (sharedSetting M Sig' γ hγ hSig') W' P' →
          W' = c⁻¹ • W) ∧
    (∀ g : ℝ, (∀ i, γ i = g) →
      ∀ (Sig' : Matrix (Fin n) (Fin n) ℝ) (hSig' : Sig'.PosDef), (Sig' - Sig).PosDef →
        ∀ M : Matrix (Fin n) (Fin n) ℝ, M + Mᵀ ≠ 0 →
          ∀ W P W' P' : Matrix (Fin n) (Fin n) ℝ, Stable (sharedSetting M Sig γ hγ hSig) W P →
            Stable (sharedSetting M Sig' γ hγ hSig') W' P' →
            Matrix.trace (Mᵀ * (W' - W)) < 0) := by
              have hu : ∀ (M S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (W P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
                  (sharedSetting M S γ hγ hS).utility i W P = (fun j => W j i) ⬝ᵥ (fun j => M j i - P j i) -
                    γ i * ((fun j => W j i) ⬝ᵥ (S *ᵥ fun j => W j i)) := fun _ _ _ _ _ _ => rfl
              have hexp : ∀ (S : Matrix (Fin n) (Fin n) ℝ), Sᵀ = S → ∀ (w d mp : Fin n → ℝ) (c : ℝ),
                  (w + d) ⬝ᵥ mp - c * ((w + d) ⬝ᵥ S *ᵥ (w + d)) = w ⬝ᵥ mp - c * (w ⬝ᵥ S *ᵥ w) +
                    d ⬝ᵥ (mp - (2*c) • S *ᵥ w) - c * (d ⬝ᵥ S *ᵥ d) := by
                intro S hS w d mp c
                have h1 : w ⬝ᵥ S *ᵥ d = d ⬝ᵥ S *ᵥ w := by
                  rw [dotProduct_mulVec, ← hS, vecMul_transpose, dotProduct_comm, hS]
                simp only [add_dotProduct, dotProduct_add, mulVec_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
                rw [h1]; ring
              have hSW : ∀ (S W : Matrix (Fin n) (Fin n) ℝ) (a i : Fin n), (S * W) a i = (S *ᵥ fun j => W j i) a := by
                intro S W a i; simp [mul_apply, mulVec, dotProduct]
              have hGt : (Gam γ)ᵀ = Gam γ := by simp [Gam]
              have hchar : ∀ (M S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (W : Matrix (Fin n) (Fin n) ℝ),
                  (∃ P, Stable (sharedSetting M S γ hγ hS) W P) ↔
                    (Wᵀ = W ∧ (2:ℝ) • (S * W * Gam γ + Gam γ * W * S) = M + Mᵀ) := by
                intro M S hS W
                have hSt : Sᵀ = S := hS.1
                constructor
                · rintro ⟨P, ⟨hWs, hPs, -⟩, hmax⟩
                  have hfoc : M - P = (2:ℝ) • (S * W * Gam γ) := by
                    ext a i
                    set g : Fin n → ℝ := fun a => M a i - P a i - 2 * γ i * (S * W) a i with hg
                    suffices g = 0 by
                      have := congrFun this a
                      simp only [hg, Pi.zero_apply] at this
                      simp [Gam, mul_diagonal]; linarith
                    by_contra hg0
                    have hα : 0 < g ⬝ᵥ g := by
                      have h0 : 0 ≤ g ⬝ᵥ g := by
                        simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)
                      rcases lt_or_eq_of_le h0 with h | h
                      · exact h
                      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hg0
                    have hβ : 0 < g ⬝ᵥ S *ᵥ g := by simpa using hS.dotProduct_mulVec_pos hg0
                    set α := g ⬝ᵥ g
                    set β := γ i * (g ⬝ᵥ S *ᵥ g) with hβdef
                    have hβ' : 0 < β := mul_pos (hγ i) hβ
                    set t : ℝ := α / (2 * β)
                    let Dm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b =>
                      if b = i then t * g a else if a = i then t * g b else 0
                    have hfeas : Feasible (sharedSetting M S γ hγ hS) (W + Dm) P := by
                      refine ⟨?_, hPs, ?_⟩
                      · ext a b
                        have hab := congrFun (congrFun hWs a) b
                        simp only [transpose_apply] at hab
                        simp only [transpose_apply, Matrix.add_apply, Dm, of_apply, hab]
                        split_ifs <;> simp_all
                      · intro a k hk; simp [sharedSetting] at hk
                    have h := hmax i (W + Dm) hfeas
                    rw [hu, hu] at h
                    have hcol : (fun j => (W + Dm) j i) = (fun j => W j i) + t • g := by
                      ext j; simp [Dm]
                    rw [hcol, hexp S hSt] at h
                    have hgg : (fun j => M j i - P j i) - (2 * γ i) • S *ᵥ (fun j => W j i) = g := by
                      ext j; simp [hg, hSW] <;> ring
                    rw [hgg] at h
                    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h
                    have : t * α - γ i * (t * (t * (g ⬝ᵥ S *ᵥ g))) = α ^ 2 / (4 * β) := by
                      simp only [t, hβdef]; field_simp; ring
                    have : 0 < α ^ 2 / (4 * β) := by positivity
                    linarith
                  refine ⟨hWs, ?_⟩
                  have hfocT := congrArg transpose hfoc
                  simp only [transpose_sub, hPs, transpose_smul, transpose_mul, hGt, hWs, hSt] at hfocT
                  rw [smul_add, ← hfoc, Matrix.mul_assoc, ← hfocT]; abel
                · rintro ⟨hWs, hL⟩
                  refine ⟨M - (2:ℝ) • (S * W * Gam γ), ⟨hWs, ?_, ?_⟩, ?_⟩
                  · rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hGt, hWs, hSt]
                    rw [smul_add] at hL
                    rw [← sub_eq_zero, ← neg_eq_zero]; rw [← sub_eq_zero] at hL; rw [← hL]
                    simp only [Matrix.mul_assoc]; abel
                  · intro a k hk; simp [sharedSetting] at hk
                  · intro i W' hW'
                    rw [hu, hu]
                    have hcol : (fun j => W' j i) = (fun j => W j i) + ((fun j => W' j i) - (fun j => W j i)) := by
                      abel
                    rw [hcol, hexp S hSt]
                    have hgg : (fun j => M j i - (M - (2:ℝ) • (S * W * Gam γ)) j i) - (2 * γ i) • S *ᵥ (fun j => W j i) = 0 := by
                      ext j
                      simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Gam, mul_diagonal, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
                      rw [hSW]; ring
                    rw [hgg]
                    have : 0 ≤ ((fun j => W' j i) - (fun j => W j i)) ⬝ᵥ S *ᵥ ((fun j => W' j i) - (fun j => W j i)) := by
                      have := hS.posSemidef.dotProduct_mulVec_nonneg ((fun j => W' j i) - (fun j => W j i))
                      simpa only [star_trivial] using this
                    have := mul_nonneg (hγ i).le this
                    simp only [dotProduct_zero]
                    linarith
              have hdiag : ∀ (S B : Matrix (Fin n) (Fin n) ℝ) (s : Fin n),
                  (Bᵀ * S * B) s s = (fun a => B a s) ⬝ᵥ S *ᵥ (fun a => B a s) := by
                intro S B s
                simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
              have hQ : ∀ (S : Matrix (Fin n) (Fin n) ℝ), S.PosDef → ∀ (X : Matrix (Fin n) (Fin n) ℝ)
                  (w : Fin n → ℝ), (∀ i, 0 < w i) →
                  0 ≤ ∑ i, w i * (Xᵀ * S * X) i i ∧ (∑ i, w i * (Xᵀ * S * X) i i = 0 → X = 0) := by
                intro S hS X w hw
                have hnn : ∀ i, 0 ≤ w i * (Xᵀ * S * X) i i := by
                  intro i
                  rw [hdiag]
                  have := hS.posSemidef.dotProduct_mulVec_nonneg (fun a => X a i)
                  simp only [star_trivial] at this
                  exact mul_nonneg (hw i).le this
                refine ⟨Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
                have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h0
                ext a i
                by_contra hne
                have hcol : (fun a => X a i) ≠ 0 := by
                  intro h; exact hne (congrFun h a)
                have := hS.dotProduct_mulVec_pos hcol
                simp only [star_trivial] at this
                have h2 := h1 i (Finset.mem_univ _)
                rw [hdiag] at h2
                have := mul_pos (hw i) this
                simp only [Matrix.zero_apply] at hne
                linarith
              have hTr : ∀ (S : Matrix (Fin n) (Fin n) ℝ), Sᵀ = S → ∀ (D : Matrix (Fin n) (Fin n) ℝ), Dᵀ = D →
                  trace (Dᵀ * (S * D * Gam γ + Gam γ * D * S)) = 2 * ∑ i, γ i * (Dᵀ * S * D) i i := by
                intro S hS D hD
                have e1 : trace (Dᵀ * (S * D * Gam γ)) = ∑ i, γ i * (Dᵀ * S * D) i i := by
                  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
                  simp only [trace, Gam, mul_diagonal, diag_apply]
                  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
                have e2 : trace (Dᵀ * (Gam γ * D * S)) = trace (Dᵀ * (S * D * Gam γ)) := by
                  rw [show Dᵀ * (Gam γ * D * S) = (Dᵀ * Gam γ) * (D * S) by simp only [Matrix.mul_assoc]]
                  rw [Matrix.trace_mul_comm]
                  rw [show D * S * (Dᵀ * Gam γ) = Dᵀ * (S * D * Gam γ) by rw [hD]; simp only [Matrix.mul_assoc]]
                rw [Matrix.mul_add, trace_add, e2, e1]; ring
              have huniq : ∀ (S : Matrix (Fin n) (Fin n) ℝ), S.PosDef → ∀ (W1 W2 : Matrix (Fin n) (Fin n) ℝ),
                  W1ᵀ = W1 → W2ᵀ = W2 →
                  (2:ℝ) • (S * W1 * Gam γ + Gam γ * W1 * S) = (2:ℝ) • (S * W2 * Gam γ + Gam γ * W2 * S) →
                  W1 = W2 := by
                intro S hS W1 W2 h1 h2 hL
                have hL' : S * (W1 - W2) * Gam γ + Gam γ * (W1 - W2) * S = 0 := by
                  have := congrArg (fun Z => (1/2:ℝ) • Z) hL
                  simp only [smul_smul] at this
                  norm_num at this
                  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, this, sub_self]
                have hDs : (W1 - W2)ᵀ = W1 - W2 := by rw [transpose_sub, h1, h2]
                have := hTr S hS.1 (W1 - W2) hDs
                rw [hL', Matrix.mul_zero, trace_zero] at this
                have h0 : ∑ i, γ i * ((W1 - W2)ᵀ * S * (W1 - W2)) i i = 0 := by linarith
                exact sub_eq_zero.mp ((hQ S hS (W1 - W2) γ hγ).2 h0)
              have hQ1 : ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef → ∀ (X : Matrix (Fin n) (Fin n) ℝ),
                  0 ≤ trace (Xᵀ * A * X) ∧ (trace (Xᵀ * A * X) = 0 → X = 0) := by
                intro A hA X
                have := hQ A hA X (fun _ => 1) (fun _ => one_pos)
                simpa only [one_mul, trace, diag_apply] using this
              have hlin : ∀ (Wf : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ),
                  (∀ M', ∃ P, Stable (sharedSetting M' Sig γ hγ hSig) (Wf M') P) →
                  ∀ (M E : Matrix (Fin n) (Fin n) ℝ) (h : ℝ), Wf (M + h • E) = Wf M + h • (Wf (M + E) - Wf M) := by
                intro Wf hWf M E h
                obtain ⟨h1s, h1L⟩ := (hchar _ Sig hSig _).mp (hWf (M + h • E))
                obtain ⟨h2s, h2L⟩ := (hchar _ Sig hSig _).mp (hWf M)
                obtain ⟨h3s, h3L⟩ := (hchar _ Sig hSig _).mp (hWf (M + E))
                apply huniq Sig hSig _ _ h1s (by rw [transpose_add, transpose_smul, transpose_sub, h2s, h3s])
                rw [h1L]
                have : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
                    (2:ℝ) • (Sig * (A + h • (B - A)) * Gam γ + Gam γ * (A + h • (B - A)) * Sig) =
                    (2:ℝ) • (Sig * A * Gam γ + Gam γ * A * Sig) + h • ((2:ℝ) • (Sig * B * Gam γ + Gam γ * B * Sig) -
                      (2:ℝ) • (Sig * A * Gam γ + Gam γ * A * Sig)) := by
                  intro A B
                  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
                    Matrix.smul_mul]
                  module
                rw [this, h2L, h3L]; simp only [transpose_add, transpose_smul]; module
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro lam V hV hA Wf hWf M i j k l
                set E := vecMulVec (Pi.single k (1:ℝ)) (Pi.single l 1) with hE
                set R := GamInvSqrt γ with hR
                set T := GamSqrt γ with hT
                set A := R * Sig * R with hAdef
                set Λ := diagonal lam with hΛ
                have hsq : ∀ a, Real.sqrt (γ a) ≠ 0 := fun a => (Real.sqrt_pos.mpr (hγ a)).ne'
                have hRT : R * T = 1 := by
                  rw [hR, hT, GamInvSqrt, GamSqrt, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext a; exact inv_mul_cancel₀ (hsq a)
                have hTR : T * R = 1 := by
                  rw [hR, hT, GamInvSqrt, GamSqrt, diagonal_mul_diagonal, ← diagonal_one]
                  congr 1; funext a; exact mul_inv_cancel₀ (hsq a)
                have hRG : R * Gam γ = T := by
                  rw [hR, hT, GamInvSqrt, GamSqrt, Gam, diagonal_mul_diagonal]
                  congr 1; funext a
                  have := Real.mul_self_sqrt (hγ a).le
                  field_simp [hsq a]; linarith
                have hGR : Gam γ * R = T := by
                  rw [hR, hT, GamInvSqrt, GamSqrt, Gam, diagonal_mul_diagonal]
                  congr 1; funext a
                  have := Real.mul_self_sqrt (hγ a).le
                  field_simp [hsq a]; linarith
                have hRt : Rᵀ = R := by rw [hR, GamInvSqrt, diagonal_transpose]
                have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
                have hSR : Sig * R = T * A := by
                  rw [hAdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTR, Matrix.one_mul]
                have hRS : R * Sig = A * T := by
                  rw [hAdef, Matrix.mul_assoc (R * Sig) R T, hRT, Matrix.mul_one]
                have hAsym : Aᵀ = A := by
                  rw [hAdef, transpose_mul, transpose_mul, hRt, (show Sigᵀ = Sig from hSig.1), Matrix.mul_assoc]
                have hAt : Vᵀ * A = Λ * Vᵀ := by
                  have := congrArg transpose hA
                  rw [Matrix.transpose_mul A V, Matrix.transpose_mul V Λ, hAsym, hΛ, diagonal_transpose] at this
                  exact this
                have hlampos : ∀ s, 0 < lam s := by
                  intro s
                  have h1 : Vᵀ * A * V = Λ := by
                    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hV, Matrix.one_mul]
                  have h2 : Vᵀ * A * V = (R * V)ᵀ * Sig * (R * V) := by
                    rw [transpose_mul, hRt, hAdef]; simp only [Matrix.mul_assoc]
                  have h3 : lam s = (fun a => (R * V) a s) ⬝ᵥ Sig *ᵥ (fun a => (R * V) a s) := by
                    rw [← hdiag, ← h2, h1, hΛ, diagonal_apply_eq]
                  have hu0 : (fun a => (R * V) a s) ≠ 0 := by
                    intro h0
                    have hz : ∀ a, V a s = 0 := by
                      intro a
                      have := congrFun h0 a
                      simp only [hR, GamInvSqrt, diagonal_mul, Pi.zero_apply] at this
                      rcases mul_eq_zero.mp this with h | h
                      · exact absurd h (inv_ne_zero (hsq a))
                      · exact h
                    have := congrFun (congrFun hV s) s
                    simp [mul_apply, hz] at this
                  rw [h3]
                  simpa only [star_trivial] using hSig.dotProduct_mulVec_pos hu0
                let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun s t =>
                  ((Real.sqrt (γ k))⁻¹ * (Real.sqrt (γ l))⁻¹) * (V k s * V l t + V l s * V k t) / (2 * (lam s + lam t))
                have hYt : Yᵀ = Y := by
                  ext s t; simp only [Y, transpose_apply, of_apply]; ring_nf
                set X := R * V * Y * Vᵀ * R with hXdef
                have hXt : Xᵀ = X := by
                  simp only [hXdef, transpose_mul, hRt, hYt, transpose_transpose, Matrix.mul_assoc]
                have hYm : (2:ℝ) • (Λ * Y + Y * Λ) = Vᵀ * R * (E + Eᵀ) * R * V := by
                  ext s t
                  have hst : lam s + lam t ≠ 0 := (add_pos (hlampos s) (hlampos t)).ne'
                  simp [hΛ, Y, mul_apply, hR, GamInvSqrt, diagonal, hE, vecMulVec_apply, Pi.single_apply]
                  simp only [mul_add, add_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, one_mul,
                    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_mul, zero_mul,
                    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                  field_simp
                  try ring
                have h1 : Sig * X * Gam γ = T * V * (Λ * Y) * Vᵀ * T := by
                  simp only [hXdef, ← Matrix.mul_assoc]
                  rw [hSR, Matrix.mul_assoc T A V, hA, Matrix.mul_assoc _ R (Gam γ), hRG]
                  simp only [← Matrix.mul_assoc]
                have h2 : Gam γ * X * Sig = T * V * (Y * Λ) * Vᵀ * T := by
                  simp only [hXdef, ← Matrix.mul_assoc]
                  rw [hGR, Matrix.mul_assoc _ R Sig, hRS, ← Matrix.mul_assoc, Matrix.mul_assoc _ Vᵀ A, hAt]
                  simp only [← Matrix.mul_assoc]
                have hX2 : (2:ℝ) • (Sig * X * Gam γ + Gam γ * X * Sig) = E + Eᵀ := by
                  have : (2:ℝ) • (Sig * X * Gam γ + Gam γ * X * Sig) = T * V * ((2:ℝ) • (Λ * Y + Y * Λ)) * Vᵀ * T := by
                    rw [h1, h2]
                    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
                  rw [this, hYm]
                  simp only [← Matrix.mul_assoc]
                  rw [Matrix.mul_assoc T V Vᵀ, hVVt, Matrix.mul_one, hTR, Matrix.one_mul,
                    Matrix.mul_assoc _ V Vᵀ, hVVt, Matrix.mul_one, Matrix.mul_assoc _ R T, hRT, Matrix.mul_one]
                obtain ⟨h2s, h2L⟩ := (hchar _ Sig hSig _).mp (hWf M)
                obtain ⟨h3s, h3L⟩ := (hchar _ Sig hSig _).mp (hWf (M + E))
                have hWX : Wf (M + E) - Wf M = X := by
                  apply huniq Sig hSig _ _ (by rw [transpose_sub, h2s, h3s]) hXt
                  rw [hX2]
                  have : (2:ℝ) • (Sig * (Wf (M + E) - Wf M) * Gam γ + Gam γ * (Wf (M + E) - Wf M) * Sig) =
                      (2:ℝ) • (Sig * Wf (M + E) * Gam γ + Gam γ * Wf (M + E) * Sig) -
                      (2:ℝ) • (Sig * Wf M * Gam γ + Gam γ * Wf M * Sig) := by
                    simp only [Matrix.mul_sub, Matrix.sub_mul]; module
                  rw [this, h2L, h3L, transpose_add]; abel
                have hfun : (fun h : ℝ => Wf (M + h • E) i j) = fun h => Wf M i j + h * X i j := by
                  funext h; rw [hlin Wf hWf M E h, hWX]; simp
                have hXij : X i j = 1 / (2 * Real.sqrt (γ i * γ j * γ k * γ l)) *
                    ∑ s, ∑ t, (V i s * V k s * V j t * V l t + V i s * V l s * V j t * V k t) / (lam s + lam t) := by
                  have hsqrt : Real.sqrt (γ i * γ j * γ k * γ l) =
                      Real.sqrt (γ i) * Real.sqrt (γ j) * Real.sqrt (γ k) * Real.sqrt (γ l) := by
                    rw [Real.sqrt_mul (by have := hγ i; have := hγ j; have := hγ k; positivity),
                      Real.sqrt_mul (by have := hγ i; have := hγ j; positivity),
                      Real.sqrt_mul (hγ i).le]
                  rw [hsqrt]
                  simp only [hXdef, Y, mul_apply, hR, GamInvSqrt, diagonal, transpose_apply, of_apply]
                  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
                    Finset.mem_univ, if_true]
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
                  have hst : lam s + lam t ≠ 0 := (add_pos (hlampos s) (hlampos t)).ne'
                  have := hsq i; have := hsq j; have := hsq k; have := hsq l
                  field_simp
                  try ring
                rw [hfun, ← hXij]
                have := ((hasDerivAt_id (0:ℝ)).mul_const (X i j)).const_add (Wf M i j)
                simpa using this
              · intro Wf hWf M i j
                set E := vecMulVec (Pi.single i (1:ℝ)) (Pi.single j 1) with hE
                set D := Wf (M + E) - Wf M with hDdef
                have hfun : (fun h : ℝ => Wf (M + h • E) i j) = fun h => Wf M i j + h * D i j := by
                  funext h; rw [hlin Wf hWf M E h]; simp [D]
                rw [hfun]
                obtain ⟨h2s, h2L⟩ := (hchar _ Sig hSig _).mp (hWf M)
                obtain ⟨h3s, h3L⟩ := (hchar _ Sig hSig _).mp (hWf (M + E))
                have hDs : Dᵀ = D := by rw [hDdef, transpose_sub, h2s, h3s]
                have hDL : (2:ℝ) • (Sig * D * Gam γ + Gam γ * D * Sig) = E + Eᵀ := by
                  have : (2:ℝ) • (Sig * D * Gam γ + Gam γ * D * Sig) =
                      (2:ℝ) • (Sig * Wf (M + E) * Gam γ + Gam γ * Wf (M + E) * Sig) -
                      (2:ℝ) • (Sig * Wf M * Gam γ + Gam γ * Wf M * Sig) := by
                    simp only [hDdef, Matrix.mul_sub, Matrix.sub_mul]; module
                  rw [this, h2L, h3L, transpose_add]; abel
                have htr : trace (Dᵀ * (E + Eᵀ)) = 2 * D i j := by
                  have hji : D j i = D i j := by
                    have := congrFun (congrFun hDs i) j; simpa only [transpose_apply] using this
                  simp [trace, mul_apply, hE, vecMulVec_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, hji]
                  ring
                have hDne : D ≠ 0 := by
                  intro h0
                  rw [h0] at hDL
                  have := congrFun (congrFun hDL i) j
                  simp [hE, vecMulVec_apply, Pi.single_apply] at this
                  split_ifs at this <;> norm_num at this
                have hQD := hQ Sig hSig D γ hγ
                have hQpos : 0 < ∑ i, γ i * (Dᵀ * Sig * D) i i :=
                  lt_of_le_of_ne hQD.1 (fun h => hDne (hQD.2 h.symm))
                have h4 : trace (Dᵀ * (E + Eᵀ)) = 2 * (2 * ∑ i, γ i * (Dᵀ * Sig * D) i i) := by
                  rw [← hDL, Matrix.mul_smul, trace_smul, hTr Sig hSig.1 D hDs, smul_eq_mul]
                have hpos : 0 < D i j := by linarith
                intro x y hxy
                simp only
                nlinarith
              · intro c Sig' hSig' hc hSc M W P hst
                obtain ⟨hWs, hL⟩ := (hchar M Sig hSig W).mp ⟨P, hst⟩
                have key : (2:ℝ) • (Sig' * (c⁻¹ • W) * Gam γ + Gam γ * (c⁻¹ • W) * Sig') = M + Mᵀ := by
                  rw [← hL, hSc]
                  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne',
                    inv_mul_cancel₀ hc.ne', one_smul]
                refine ⟨(hchar M Sig' hSig' _).mpr ⟨by rw [transpose_smul, hWs], key⟩, fun W' P' hst' => ?_⟩
                obtain ⟨hW's, hL'⟩ := (hchar M Sig' hSig' W').mp ⟨P', hst'⟩
                exact huniq Sig' hSig' _ _ hW's (by rw [transpose_smul, hWs]) (by rw [hL', key])
              · intro g hg Sig' hSig' hpos M hM W P W' P' hs hs'
                obtain ⟨hWs, hL⟩ := (hchar M Sig hSig W).mp ⟨P, hs⟩
                obtain ⟨hW's, hL'⟩ := (hchar M Sig' hSig' W').mp ⟨P', hs'⟩
                have hG : Gam γ = g • (1 : Matrix (Fin n) (Fin n) ℝ) := by
                  ext a b; simp [Gam, diagonal, hg, Matrix.one_apply]
                rw [hG] at hL hL'
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at hL hL'
                have hg0 : 0 < g := by
                  rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i0⟩⟩
                  · exact absurd (Subsingleton.elim _ _) hM
                  · exact hg i0 ▸ hγ i0
                have hSt : Sigᵀ = Sig := hSig.1
                have htT : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, Xᵀ = X → Yᵀ = Y →
                    trace (X * Sig * Y) = trace (Y * Sig * X) := by
                  intro X Y hX hY
                  rw [← trace_transpose, transpose_mul, transpose_mul, hX, hY, hSt, Matrix.mul_assoc]
                have htrM : trace (Mᵀ * (W' - W)) = (1/2) * (trace ((M + Mᵀ) * W') - trace ((M + Mᵀ) * W)) := by
                  have hX : (W' - W)ᵀ = W' - W := by rw [transpose_sub, hWs, hW's]
                  have h1 : trace (M * (W' - W)) = trace (Mᵀ * (W' - W)) := by
                    rw [← trace_transpose, transpose_mul, hX, trace_mul_comm]
                  have h2 : trace ((M + Mᵀ) * (W' - W)) = trace (M * (W' - W)) + trace (Mᵀ * (W' - W)) := by
                    rw [Matrix.add_mul, trace_add]
                  rw [Matrix.mul_sub, trace_sub] at h2
                  linarith
                have hCW : trace ((M + Mᵀ) * W) = 4 * g * trace (W * Sig * W) := by
                  rw [← hL]
                  simp only [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul]
                  rw [trace_mul_comm (Sig * W) W, ← Matrix.mul_assoc]; ring
                have hCW' : trace ((M + Mᵀ) * W') = 4 * g * trace (W' * Sig' * W') := by
                  rw [← hL']
                  simp only [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul]
                  rw [trace_mul_comm (Sig' * W') W', ← Matrix.mul_assoc]; ring
                have hCW'2 : trace ((M + Mᵀ) * W') = 4 * g * trace (W' * Sig * W) := by
                  rw [← hL]
                  simp only [Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, smul_eq_mul]
                  rw [trace_mul_comm (Sig * W) W', ← Matrix.mul_assoc, htT W W' hWs hW's]; ring
                have hbx : trace (W' * Sig' * W') = trace (W' * Sig * W) := by
                  have := hCW'.symm.trans hCW'2
                  have h4 : (4 * g) ≠ 0 := by positivity
                  exact mul_left_cancel₀ h4 this
                have hnn : 0 ≤ trace (W * Sig * W) - trace (W * Sig * W') - trace (W' * Sig * W) +
                    trace (W' * Sig * W') := by
                  have := (hQ1 Sig hSig (W - W')).1
                  rw [transpose_sub, hWs, hW's] at this
                  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub] at this
                  linarith
                rw [htT W W' hWs hW's] at hnn
                have hW'ne : W' ≠ 0 := by
                  intro h0
                  rw [h0] at hL'
                  simp at hL'
                  exact hM hL'.symm
                have hp := hQ1 (Sig' - Sig) hpos W'
                have hp' : 0 < trace (W'ᵀ * (Sig' - Sig) * W') :=
                  lt_of_le_of_ne hp.1 (fun h => hW'ne (hp.2 h.symm))
                rw [hW's, Matrix.mul_sub, Matrix.sub_mul, trace_sub] at hp'
                rw [htrM, hCW'2, hCW]
                have hba : trace (W' * Sig * W) < trace (W * Sig * W) := by linarith
                nlinarith
