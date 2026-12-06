-- Prove2me | solution 1 for MaskedLinx.corollary_3_7_finite_optimal_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:01:09.74748+00:00
-- url     : https://prove2.me/submissions/a7e7e46e-3e1f-47f3-9f9c-dada1783398d

import Mathlib
import Definitions.hex_9e.hex_24.Def_MaskedLinx_linx
namespace MaskedLinx

open Filter Topology

private theorem limits (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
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


/-- **Corollary 3.7 (a finite optimal scaling parameter exists when `s < rank C`).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Corollary 3.7, p.10:
"For all positive-semidefinite C and 0 < s < n where s < rank(C), we can find a finite optimal
scaling parameter γ̂ such that linx(C,s;γ̂) = min_{γ>0} linx(C,s;γ)."

"Finite optimal scaling parameter" is a real `γ̂ > 0` with `linx(C,s;γ̂) ≤ linx(C,s;γ)` for every
`γ > 0`.

**Formalization Note.** `rank(C)` is `Matrix.rank C` over `ℝ`; indices are `Fin n`. -/
theorem _root_.solution (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosSemidef) (s : ℕ) (hs0 : 0 < s) (hsn : s < n) (hrank : s < C.rank) :
    ∃ γhat : ℝ, 0 < γhat ∧ ∀ γ : ℝ, 0 < γ → linx C s γhat ≤ linx C s γ := by
  classical
  let F := linx C s
  have sc : LowerSemicontinuousOn F (Set.Ioi 0) := by
    apply lowerSemicontinuousOn_iSup; intro x
    apply lowerSemicontinuousOn_iSup; intro hx
    intro a ha y hy
    change 0 < a at ha
    change y < linxObjective C s a x at hy
    by_cases pd : (linxMatrix C a x).PosDef
    · let M := C * Matrix.diagonal x * C
      let N := Matrix.diagonal (fun i => 1 - x i)
      have mp : M.PosSemidef := by
        have p := (Matrix.PosSemidef.diagonal (fun i => (hx.2 i).1)).mul_mul_conjTranspose_same C
        rw [hC.isHermitian.eq] at p; exact p
      have np : N.PosSemidef := Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hx.2 i).2
      have openpd (g : ℝ) (hg : a/2 < g) : (linxMatrix C g x).PosDef := by
        change (a • M + N).PosDef at pd
        have h := (pd.smul (show (0:ℝ) < 1/2 by norm_num)).add_posSemidef ((mp.smul (sub_nonneg.mpr hg.le)).add (np.smul (show (0:ℝ) ≤ 1/2 by norm_num)))
        convert h using 1; change g • M + N = _; module
      let f (g : ℝ) := (1/2 : ℝ) * (Real.log (g • M + N).det - s*Real.log g)
      have cont : ContinuousAt f a := by
        have d : (a • M + N).det ≠ 0 := pd.det_pos.ne'
        dsimp only [f]; fun_prop (disch := first | exact d | exact ha.ne')
      rw [linxObjective,if_pos pd] at hy
      have co : ContinuousAt (fun g => (f g : EReal)) a := continuous_coe_real_ereal.continuousAt.comp cont
      have ev := (co.eventually (lt_mem_nhds hy)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
      filter_upwards [ev,(lt_mem_nhds (show a/2 < a by linarith)).filter_mono nhdsWithin_le_nhds] with g yg hg
      change y < linxObjective C s g x; rw [linxObjective,if_pos (openpd g hg)]; exact yg
    · simp [linxObjective,pd] at hy
  by_cases alltop : ∀ z, 0 < z → F z = ⊤
  · exact ⟨1,zero_lt_one,fun z hz => by change F 1 ≤ F z; rw [alltop z hz]; exact le_top⟩
  push_neg at alltop
  obtain ⟨z,hz,hval⟩ := alltop
  have vlt := lt_top_iff_ne_top.mpr hval
  obtain ⟨left,right⟩ := limits n C hC s hs0 hsn
  have hleft := left.eventually (lt_mem_nhds vlt)
  have hright := (right hrank).eventually (lt_mem_nhds vlt)
  obtain ⟨a,ha,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hleft
  obtain ⟨b,big⟩ := eventually_atTop.mp hright
  let u := min a z
  let v := max b z
  have up : 0 < u := lt_min ha hz
  have hzmem : z ∈ Set.Icc u v := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨w,hw,hwmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨z,hzmem⟩ isCompact_Icc (sc.mono fun _ h => up.trans_le h.1)
  refine ⟨w,up.trans_le hw.1,fun g hg => ?_⟩
  change F w ≤ F g
  by_cases gl : u ≤ g
  · by_cases gr : g ≤ v
    · exact hwmin ⟨gl,gr⟩
    · exact (hwmin hzmem).trans (big g ((le_max_left _ _).trans (le_of_not_ge gr))).le
  · exact (hwmin hzmem).trans (small ⟨hg,(lt_of_not_ge gl).trans_le (min_le_left _ _)⟩).le

end MaskedLinx
