-- Prove2me | solution 1 for MaskedLinx.theorem_3_6_limits
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:01:09.686359+00:00
-- url     : https://prove2.me/submissions/0f272c2b-62a4-494a-9794-3b50d7edd6c6

import Mathlib
import Definitions.hex_9e.hex_24.Def_MaskedLinx_linx

open Filter Topology
namespace MaskedLinx

/-- **Theorem 3.6 (limits of the scaled linx bound as `γ → 0` and `γ → +∞`).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Theorem 3.6, p.9:
"For all positive-semidefinite C and 0 < s < n, we have lim_{γ→0} linx(C,s;γ) = +∞.
If we further assume that s < rank(C), then lim_{γ→+∞} linx(C,s;γ) = +∞."

**Formalization Note.** `linx` is `EReal`-valued and `+∞` is `⊤`; `γ → 0` is the one-sided
limit through `γ > 0` (`𝓝[>] 0`), the domain of the scaling parameter. `rank(C)` is
`Matrix.rank C` over `ℝ`. Indices are `Fin n`. -/

theorem _root_.solution (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
    (s : ℕ) (hs0 : 0 < s) (hsn : s < n) :
    Tendsto (fun γ : ℝ => linx C s γ) (𝓝[>] 0) (𝓝 ⊤) ∧
    (s < C.rank → Tendsto (fun γ : ℝ => linx C s γ) atTop (𝓝 ⊤)) := by
  classical
  let t : ℝ := s / (n:ℝ)
  have hn : (0:ℝ) < n := by exact_mod_cast hs0.trans hsn
  have hs : (0:ℝ) < s := by exact_mod_cast hs0
  have ht : 0 < t := div_pos hs hn
  have lt : t < 1 := (div_lt_one hn).mpr (by exact_mod_cast hsn)
  let x : Fin n → ℝ := fun _ => t
  have feasible : x ∈ feasibleSet (Fin n) s := by
    refine ⟨?_,fun _ => ⟨ht.le,lt.le⟩⟩
    simp [x,t,hn.ne',field]
  let H := hC.isHermitian
  let d := H.eigenvalues
  let b (g : ℝ) (i : Fin n) := (g*t)*d i^2 + (1-t)
  have bpos (g) (hg : 0 < g) (i) : 0 < b g i := add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos hg ht).le (sq_nonneg _)) (sub_pos.mpr lt)
  have lower (g : ℝ) (hg : 0 < g) : ((((∑ i, Real.log (b g i)) - s*Real.log g)/2 : ℝ) : EReal) ≤ linx C s g := by
    let D := Matrix.diagonal d
    let u := H.eigenvectorUnitary
    let T := Unitary.conjStarAlgAut ℝ _ u
    have spec : T D = C := H.spectral_theorem.symm
    have const (z : ℝ) : Matrix.diagonal (fun _ : Fin n => z) = z • 1 := by
      ext i j; by_cases ij : i=j <;> simp [Matrix.diagonal,ij]
    have mat : linxMatrix C g x = (g*t) • (C*C) + (1-t) • 1 := by simp [linxMatrix,x,const,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    have pd : (linxMatrix C g x).PosDef := by
      rw [mat]; apply Matrix.PosDef.posSemidef_add
      · simpa [sq] using (hC.pow 2).smul (mul_pos hg ht).le
      · exact Matrix.PosDef.one.smul (sub_pos.mpr lt)
    have diag : (g*t) • (D*D) + (1-t) • 1 = Matrix.diagonal (b g) := by
      rw [←const]; ext i j; by_cases ij : i=j <;> simp [D,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,ij,b,pow_two] <;> ring
    have rep : linxMatrix C g x = T (Matrix.diagonal (b g)) := by rw [mat,←diag,map_add,map_smul,map_smul,map_one,map_mul,spec]
    have det : (linxMatrix C g x).det = ∏ i, b g i := by
      rw [rep,show T (Matrix.diagonal (b g)) = ↑u * Matrix.diagonal (b g) * star (u : Matrix _ _ ℝ) from rfl,Matrix.det_mul_comm,←Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul,Matrix.det_diagonal]
    have low : linxObjective C s g x ≤ linx C s g := le_iSup_of_le x (le_iSup_of_le feasible le_rfl)
    simpa [linxObjective,pd,det,Real.log_prod (fun i _ => (bpos g hg i).ne'),div_eq_inv_mul] using low
  constructor
  · apply EReal.tendsto_nhds_top_iff_real.mpr
    intro y
    let v := ∑ _ : Fin n, Real.log (1-t)
    filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually_le_atBot ((v-2*y-1)/s)] with g hg hlog
    have gpos : 0 < g := hg
    have hsum : v ≤ ∑ i, Real.log (b g i) := Finset.sum_le_sum fun i _ => Real.log_le_log (sub_pos.mpr lt) (le_add_of_nonneg_left (mul_nonneg (mul_pos gpos ht).le (sq_nonneg (d i))))
    have z := (le_div_iff₀ hs).mp hlog
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (lower g gpos)
  · intro hr
    apply EReal.tendsto_nhds_top_iff_real.mpr
    intro y
    let c (i : Fin n) := if d i ≠ 0 then Real.log (t*d i^2) else Real.log (1-t)
    let v := ∑ i, c i
    have diff : (0:ℝ) < (C.rank:ℝ)-s := by exact sub_pos.mpr (by exact_mod_cast hr)
    filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop ((2*y+1-v)/(C.rank-s:ℝ))] with g hg hl
    have term (i) : c i + (if d i ≠ 0 then Real.log g else 0) ≤ Real.log (b g i) := by
      by_cases hi : d i ≠ 0
      · have h := mul_pos ht (sq_pos_of_ne_zero hi)
        dsimp only [c]; rw [if_pos hi,if_pos hi,←Real.log_mul h.ne' hg.ne']; apply Real.log_le_log (mul_pos h hg); dsimp [b]; nlinarith
      · simp [c,hi,not_ne_iff.mp hi,b]
    have count : (Finset.univ.filter fun i => d i ≠ 0).card = C.rank := by rw [H.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    have total := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => term i)
    simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count] at total
    change v + _ ≤ _ at total
    have z := (div_le_iff₀ diff).mp hl
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by nlinarith)) (lower g hg)

end MaskedLinx
