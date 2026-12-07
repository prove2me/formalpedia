-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:13:07.512665+00:00
-- url     : https://prove2.me/submissions/6e5aa84d-6b60-4d1b-9f5e-e57e943ff895

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_ae.hex_86.Def_IncentiveFinNet_Supplement_sharedSetting

open Matrix

open IncentiveFinNet
open IncentiveFinNet.Supplement

/-- **Theorem 8 (Non-identifiability of risk-aversion versus expected returns)**, Jalan,
Chakrabarti, Sarkar, arXiv:2212.06808v3, §4.2, p.25 (restated and proved in A.16, pp.50–51):
"Consider two network settings `S = (µ_i, Σ, γ_i)_{i∈[n]}` and `S′ = (µ_i, Σ, γ′_i)_{i∈[n]}` which
differ only in the risk-aversions of firms `J = {j | γ_j ≠ γ′_j} ⊆ [n]`. Then, there exists a
setting `S† = (µ†_i, Σ, γ_i)_{i∈[n]}` such that `µ_i = µ†_i` for all `i ∉ J` and the stable networks
under `S†` and `S′` are identical."

Stated for every `M` (columns `µ_i`), `Σ ≻ 0`, `γ, γ′ > 0`: there is `M†` (columns `µ†_i`) whose
column `i` equals that of `M` whenever `γ_i = γ′_i`, such that a matrix `W` is the network of a
stable point of `S† = (M†, Σ, γ)` iff it is the network of a stable point of `S′ = (M, Σ, γ′)`.

**Formalization Note**
* Settings written `(µ_i, Σ, γ_i)` without `Ψ_i` have all edges allowed (Definition 1, p.10); they
  are `sharedSetting`.
* "The stable networks are identical" compares the networks `W`, not the prices: the sets
  `{W | ∃ P, (W, P) stable}` coincide. -/
theorem solution {n : ℕ} (M Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosDef)
    (γ γ' : Fin n → ℝ) (hγ : ∀ i, 0 < γ i) (hγ' : ∀ i, 0 < γ' i) :
    ∃ Mdag : Matrix (Fin n) (Fin n) ℝ, (∀ i, γ i = γ' i → ∀ k, Mdag k i = M k i) ∧
      ∀ W : Matrix (Fin n) (Fin n) ℝ,
        (∃ P, Stable (sharedSetting Mdag Sig γ hγ hSig) W P) ↔
          (∃ P, Stable (sharedSetting M Sig γ' hγ' hSig) W P) := by
            have hSigT : Sigᵀ = Sig := by
              have := hSig.isHermitian
              simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
            have hsymdot : ∀ x y : Fin n → ℝ, x ⬝ᵥ (Sig *ᵥ y) = y ⬝ᵥ (Sig *ᵥ x) := by
              intro x y
              rw [dotProduct_mulVec, ← mulVec_transpose, hSigT, dotProduct_comm]
            have hqnn : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Sig *ᵥ x) := by
              intro x
              simpa using hSig.posSemidef.dotProduct_mulVec_nonneg x
            have hqz : ∀ x : Fin n → ℝ, x ⬝ᵥ (Sig *ᵥ x) = 0 → x = 0 := by
              intro x hx
              by_contra hne
              have := hSig.dotProduct_mulVec_pos hne
              simp at this
              linarith
            have hcolmul : ∀ (D : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
                (Sig * D) a b = (Sig *ᵥ fun j => D j b) a := by
              intro D a b
              simp [mul_apply, mulVec, dotProduct]
            -- uniqueness
            have uniq : ∀ g : Fin n → ℝ, (∀ i, 0 < g i) → ∀ D : Matrix (Fin n) (Fin n) ℝ, Dᵀ = D →
                (∀ a b, g b * (Sig * D) a b = -(g a * (Sig * D) b a)) → D = 0 := by
              intro g hg D hD hanti
              have hDs : ∀ a b, D a b = D b a := by
                intro a b
                have := congrFun (congrFun hD b) a
                simpa [transpose_apply] using this
              set S := ∑ a, ∑ b, D a b * (g b * (Sig * D) a b) with hS
              have hS0 : S = 0 := by
                have h1 : S = ∑ a, ∑ b, D b a * (g a * (Sig * D) b a) := by
                  rw [hS, Finset.sum_comm]
                have h2 : S = -S := by
                  calc S = ∑ a, ∑ b, D b a * (g a * (Sig * D) b a) := h1
                    _ = ∑ a, ∑ b, -(D a b * (g b * (Sig * D) a b)) := by
                      apply Finset.sum_congr rfl; intro a _
                      apply Finset.sum_congr rfl; intro b _
                      rw [hDs b a, hanti a b]; ring
                    _ = -S := by simp [hS, Finset.sum_neg_distrib]
                linarith
              have hS' : S = ∑ b, g b * ((fun j => D j b) ⬝ᵥ (Sig *ᵥ fun j => D j b)) := by
                rw [hS, Finset.sum_comm]
                apply Finset.sum_congr rfl; intro b _
                simp only [dotProduct, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro a _
                rw [hcolmul]; ring
              have hterm : ∀ b ∈ Finset.univ, 0 ≤ g b * ((fun j => D j b) ⬝ᵥ (Sig *ᵥ fun j => D j b)) :=
                fun b _ => mul_nonneg (hg b).le (hqnn _)
              have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (hS' ▸ hS0)
              ext a b
              have hb := hall b (Finset.mem_univ _)
              have hq : (fun j => D j b) ⬝ᵥ (Sig *ᵥ fun j => D j b) = 0 := by
                rcases mul_eq_zero.1 hb with h | h
                · exact absurd h (hg b).ne'
                · exact h
              have := congrFun (hqz _ hq) a
              simpa using this
            -- existence
            have exist : ∀ g : Fin n → ℝ, (∀ i, 0 < g i) → ∀ C : Matrix (Fin n) (Fin n) ℝ, Cᵀ = C →
                ∃ W : Matrix (Fin n) (Fin n) ℝ, Wᵀ = W ∧
                  ∀ a b, g b * (Sig * W) a b + g a * (Sig * W) b a = C a b := by
              intro g hg C hC
              let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
                { toFun := fun W => Sig * W * diagonal g + (Sig * W * diagonal g)ᵀ + (W - Wᵀ)
                  map_add' := by
                    intro A B
                    simp only [Matrix.mul_add, Matrix.add_mul, transpose_add]
                    abel
                  map_smul' := by
                    intro c A
                    simp only [Matrix.mul_smul, Matrix.smul_mul, transpose_smul, RingHom.id_apply,
                      smul_add, smul_sub ] }
              have hLapp : ∀ W a b, L W a b = (Sig * W) a b * g b + (Sig * W) b a * g a + (W a b - W b a) := by
                intro W a b
                show (Sig * W * diagonal g) a b + (Sig * W * diagonal g) b a + (W a b - W b a) = _
                rw [mul_diagonal, mul_diagonal]
              have hinj : Function.Injective L := by
                rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
                intro W hW
                have hW' : ∀ a b, L W a b = 0 := fun a b => by rw [hW]; rfl
                have hsymm : Wᵀ = W := by
                  ext a b
                  have h1 := hW' a b
                  have h2 := hW' b a
                  rw [hLapp] at h1 h2
                  simp only [transpose_apply]
                  linarith
                apply uniq g hg W hsymm
                intro a b
                have h1 := hW' a b
                rw [hLapp] at h1
                have : W a b = W b a := by
                  have := congrFun (congrFun hsymm b) a
                  simpa [transpose_apply] using this
                linarith
              obtain ⟨W, hW⟩ := (LinearMap.injective_iff_surjective.1 hinj) C
              have hC' : ∀ a b, C a b = C b a := by
                intro a b
                have := congrFun (congrFun hC b) a
                simpa [transpose_apply] using this
              have hWs : ∀ a b, W a b = W b a := by
                intro a b
                have h1 := hLapp W a b
                have h2 := hLapp W b a
                rw [hW] at h1 h2
                rw [hC' a b] at h1
                linarith
              refine ⟨W, ?_, ?_⟩
              · ext a b; simp only [transpose_apply]; exact hWs b a
              · intro a b
                have h1 := hLapp W a b
                rw [hW, hWs a b] at h1
                linarith
            have symE : ∀ (r : Fin n → ℝ) (b : Fin n) (W : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
                ∃ E : Matrix (Fin n) (Fin n) ℝ, Eᵀ = E ∧ (fun j => (W + t • E) j b) = (fun j => W j b) + t • r := by
              intro r b W t
              refine ⟨of fun a k => if k = b then r a else if a = b then r k else 0, ?_, ?_⟩
              · ext a k
                simp only [transpose_apply, of_apply]
                by_cases h1 : a = b <;> by_cases h2 : k = b
                · subst h1; subst h2; simp
                · simp [h1, h2]
                · simp [h1, h2]
                · simp [h1, h2]
              · funext j; simp
            -- characterization
            have char : ∀ (N : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (hg : ∀ i, 0 < g i)
                (W : Matrix (Fin n) (Fin n) ℝ),
                (∃ P, Stable (sharedSetting N Sig g hg hSig) W P) ↔
                  (Wᵀ = W ∧ ∀ a b, N a b - 2 * g b * (Sig * W) a b = -(N b a - 2 * g a * (Sig * W) b a)) := by
              intro N g hg W
              constructor
              · rintro ⟨P, ⟨hW, hP, -⟩, hopt⟩
                refine ⟨hW, ?_⟩
                have foc : ∀ b a, N a b - P a b = 2 * g b * (Sig * W) a b := by
                  intro b
                  set w : Fin n → ℝ := fun j => W j b with hw
                  set c : Fin n → ℝ := fun j => N j b - P j b with hc
                  set r : Fin n → ℝ := c - (2 * g b) • (Sig *ᵥ w) with hr
                  suffices hr0 : r = 0 by
                    intro a
                    have := congrFun hr0 a
                    simp only [hr, hc, hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
                    rw [hcolmul]
                    linarith
                  have key : ∀ t : ℝ, t * (r ⬝ᵥ r) ≤ t ^ 2 * (g b * (r ⬝ᵥ (Sig *ᵥ r))) := by
                    intro t
                    obtain ⟨E, hE, hcol⟩ := symE r b W t
                    have hfeas : Feasible (sharedSetting N Sig g hg hSig) (W + t • E) P :=
                      ⟨by rw [transpose_add, transpose_smul, hE, hW], hP,
                        fun i k hk => by simp [sharedSetting] at hk⟩
                    have h := hopt b _ hfeas
                    simp only [NetworkSetting.utility, sharedSetting] at h
                    have h' : (w + t • r) ⬝ᵥ c - g b * ((w + t • r) ⬝ᵥ (Sig *ᵥ (w + t • r))) ≤
                        w ⬝ᵥ c - g b * (w ⬝ᵥ (Sig *ᵥ w)) := by
                      rw [← hcol]; exact h
                    have e1 : (w + t • r) ⬝ᵥ c = w ⬝ᵥ c + t * (r ⬝ᵥ c) := by
                      simp [add_dotProduct, smul_dotProduct]
                    have e2 : (w + t • r) ⬝ᵥ (Sig *ᵥ (w + t • r)) =
                        w ⬝ᵥ (Sig *ᵥ w) + 2 * t * (r ⬝ᵥ (Sig *ᵥ w)) + t ^ 2 * (r ⬝ᵥ (Sig *ᵥ r)) := by
                      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
                        dotProduct_smul, smul_eq_mul]
                      rw [hsymdot w r]; ring
                    have hrr : r ⬝ᵥ r = r ⬝ᵥ c - 2 * g b * (r ⬝ᵥ (Sig *ᵥ w)) := by
                      calc r ⬝ᵥ r = r ⬝ᵥ (c - (2 * g b) • (Sig *ᵥ w)) := rfl
                        _ = _ := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
                    rw [e1, e2] at h'
                    rw [hrr]
                    nlinarith [h']
                  set s := r ⬝ᵥ r with hs
                  set q := g b * (r ⬝ᵥ (Sig *ᵥ r)) with hq
                  have hq0 : 0 ≤ q := mul_nonneg (hg b).le (hqnn r)
                  set t := s / (q + 1) with ht
                  have ht' : t * (q + 1) = s := div_mul_cancel₀ s (by linarith)
                  have hk := key t
                  have h1 : t * s = t ^ 2 * (q + 1) := by rw [← ht']; ring
                  have h2 : t ^ 2 = 0 := by nlinarith [sq_nonneg t]
                  have h3 : t = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
                  have h4 : s = 0 := by rw [← ht', h3]; ring
                  exact dotProduct_self_eq_zero.1 h4
                intro a b
                have hPab : P b a = -P a b := by
                  have := congrFun (congrFun hP a) b
                  simpa [transpose_apply] using this
                have f1 := foc b a
                have f2 := foc a b
                linarith
              · rintro ⟨hW, hP⟩
                let P : Matrix (Fin n) (Fin n) ℝ := of fun a b => N a b - 2 * g b * (Sig * W) a b
                refine ⟨P, ⟨hW, ?_, ?_⟩, ?_⟩
                · ext a b
                  rw [transpose_apply, neg_apply]
                  simp only [P, of_apply]
                  linarith [hP b a]
                · intro i k hk; simp [sharedSetting] at hk
                · intro i W' _
                  simp only [NetworkSetting.utility, sharedSetting]
                  set w : Fin n → ℝ := fun j => W j i with hw
                  set v : Fin n → ℝ := fun j => W' j i with hv
                  have hc : ∀ j, N j i - P j i = 2 * g i * (Sig *ᵥ w) j := by
                    intro j; simp only [P, of_apply]; rw [hcolmul]; ring
                  have e1 : ∀ X : Matrix (Fin n) (Fin n) ℝ, ∑ j, X j i * (N j i - P j i) =
                      2 * g i * ((fun j => X j i) ⬝ᵥ (Sig *ᵥ w)) := by
                    intro X
                    rw [dotProduct, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro j _
                    rw [hc]; ring
                  rw [e1, e1]
                  have expand : (w - v) ⬝ᵥ (Sig *ᵥ (w - v)) =
                      w ⬝ᵥ (Sig *ᵥ w) - 2 * (v ⬝ᵥ (Sig *ᵥ w)) + v ⬝ᵥ (Sig *ᵥ v) := by
                    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
                    rw [hsymdot w v]; ring
                  have hnn := mul_nonneg (hg i).le (hqnn (w - v))
                  rw [expand] at hnn
                  nlinarith [hnn]
            -- main construction
            obtain ⟨W0, hW0s, hW0⟩ := exist (fun i => 2 * γ' i) (fun i => by have := hγ' i; linarith)
              (M + Mᵀ) (by rw [transpose_add, transpose_transpose, add_comm])
            simp only [Matrix.add_apply, transpose_apply] at hW0
            refine ⟨of fun a b => M a b - 2 * γ' b * (Sig * W0) a b + 2 * γ b * (Sig * W0) a b, ?_, ?_⟩
            · intro i hi k
              simp only [of_apply]
              rw [hi]; ring
            · intro W
              rw [char, char]
              have hsub : ∀ a b, (Sig * (W - W0)) a b = (Sig * W) a b - (Sig * W0) a b := by
                intro a b; rw [Matrix.mul_sub, Matrix.sub_apply]
              have hDT : Wᵀ = W → (W - W0)ᵀ = W - W0 := by
                intro hW; rw [transpose_sub, hW, hW0s]
              constructor
              · rintro ⟨hW, h⟩
                have hWW : W = W0 := by
                  have := uniq γ hγ (W - W0) (hDT hW) (by
                    intro a b
                    have h1 := h a b
                    have h2 := hW0 a b
                    simp only [of_apply] at h1
                    rw [hsub, hsub]
                    linear_combination (-1/2 : ℝ) * h1 - (1/2 : ℝ) * h2)
                  exact sub_eq_zero.1 this
                subst hWW
                refine ⟨hW, fun a b => ?_⟩
                linear_combination (-1 : ℝ) * hW0 a b
              · rintro ⟨hW, h⟩
                have hWW : W = W0 := by
                  have := uniq γ' hγ' (W - W0) (hDT hW) (by
                    intro a b
                    have h1 := h a b
                    have h2 := hW0 a b
                    rw [hsub, hsub]
                    linear_combination (-1/2 : ℝ) * h1 - (1/2 : ℝ) * h2)
                  exact sub_eq_zero.1 this
                subst hWW
                refine ⟨hW, fun a b => ?_⟩
                simp only [of_apply]
                linear_combination (-1 : ℝ) * hW0 a b
