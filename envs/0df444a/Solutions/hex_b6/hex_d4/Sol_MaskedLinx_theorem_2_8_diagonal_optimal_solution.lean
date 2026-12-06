-- Prove2me | solution 1 for MaskedLinx.theorem_2_8_diagonal_optimal_solution
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:31:10.412392+00:00
-- url     : https://prove2.me/submissions/4a2f2cd8-00f3-4af9-89a3-c6920b0ffb66

import Mathlib
import Definitions.hex_e2.hex_39.Def_MaskedLinx_IsOptimalSolution
namespace MaskedLinx

private def factor28 (d x : ℝ) := 1 + (d^2-1)*x

private lemma factorPos28 {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x ∧ x ≤ 1) : 0 < factor28 d x := by
  by_cases h : x = 0
  · simp [factor28,h]
  · have t := mul_pos (sq_pos_of_pos hd) (lt_of_le_of_ne hx.1 (Ne.symm h)); dsimp [factor28]; linarith [hx.2]

private lemma score28 {ι : Type*} [Fintype ι] [DecidableEq ι] (d x : ι → ℝ) (s : ℕ) (hd : ∀ i, 0<d i) (hx : ∀ i, 0≤x i ∧ x i≤1) :
    linxObjective (Matrix.diagonal d) s 1 x = (((1/2:ℝ)*∑ i, Real.log (factor28 (d i) (x i)):ℝ):EReal) := by
  have mat : linxMatrix (Matrix.diagonal d) 1 x = Matrix.diagonal (fun i => factor28 (d i) (x i)) := by
    simp only [linxMatrix,one_smul,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]; congr 1; funext i; dsimp [factor28]; ring
  have pos (i) := factorPos28 (hd i) (hx i)
  have pd := Matrix.PosDef.diagonal pos
  simp [linxObjective,mat,pd,Matrix.det_diagonal,Real.log_prod (fun i _ => (pos i).ne')]

private lemma interpolate28 {ι : Type*} [Fintype ι] (l u : ι → ℝ) (t : ℝ) (hlu : ∀ i, l i ≤ u i) (hl : ∑ i,l i ≤ t) (hu : t ≤ ∑ i,u i) :
    ∃ z : ι → ℝ, (∀ i, l i ≤ z i ∧ z i ≤ u i) ∧ ∑ i,z i = t := by
  by_cases h : ∑ i,u i = ∑ i,l i
  · exact ⟨l,fun i => ⟨le_rfl,hlu i⟩,by linarith⟩
  let a := (t - ∑ i,l i) / ((∑ i,u i) - ∑ i,l i)
  have p : 0 < (∑ i,u i) - ∑ i,l i := by linarith [lt_of_le_of_ne (hl.trans hu) (Ne.symm h)]
  have al : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) p.le
  have au : a ≤ 1 := (div_le_one p).mpr (by linarith)
  refine ⟨fun i => l i + a*(u i-l i),fun i => ⟨by linarith [mul_nonneg al (sub_nonneg.mpr (hlu i))],by linarith [mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr (hlu i))]⟩,?_⟩
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]; dsimp only [a]; rw [div_mul_cancel₀ _ p.ne']; ring

private lemma logMono28 {d x y : ℝ} (hd : 0<d) (hx : 0≤x ∧ x≤1) (h : (d^2-1)*x ≤ (d^2-1)*y) : Real.log (factor28 d x) ≤ Real.log (factor28 d y) := Real.log_le_log (factorPos28 hd hx) (by unfold factor28; linarith)


/-- **Theorem 2.8 (an optimal solution of (1) for diagonal `C`).**
Chen, Fampa, Lee, *Masking Anstreicher's linx bound for improved entropy bounds*,
arXiv:2106.02980v1, Theorem 2.8, p.5:
"Let C := Diag(d), where d ∈ ℝⁿ satisfies d₁ ≥ d₂ ≥ ··· ≥ dₙ > 0. Let L := {i ∈ N : dᵢ < 1},
E := {i ∈ N : dᵢ = 1}, and G := {i ∈ N : dᵢ > 1}. Then x̂ defined below is an optimal solution
for (1).
(i) If s ≤ |G|, let x̃ ∈ ℝ^{|G|} be the optimal solution of (1̃), which is (1) with (C,s) replaced
by (C̃,s̃) as follows: C̃ := Diag(d̃), where d̃ ∈ ℝ^{|G|}, d̃ᵢ := dᵢ, 1 ≤ i ≤ |G|, and s̃ := s. Then,
x̂ᵢ := x̃ᵢ, for i ∈ G; 0, for i ∈ E ∪ L.
(ii) If |G| < s ≤ |G ∪ E|, let x̃ᵢ, i ∈ E be any value such that 0 ≤ x̃ᵢ ≤ 1 and
Σ_{i∈E} x̃ᵢ = s − |G|. Then, x̂ᵢ := 1, for i ∈ G; x̃ᵢ, for i ∈ E; 0, for i ∈ L.
(iii) If |G ∪ E| < s, let x̃ ∈ ℝ^{|L|} be the optimal solution of (1̃), which is (1) with (C,s)
replaced by (C̃,s̃) as follows: C̃ := Diag(d̃) such that d̃ ∈ ℝ^{|L|}, d̃ᵢ = d_{i+|G∪E|},
1 ≤ i ≤ |L|, and s̃ := s − |G ∪ E|. Then, x̂ᵢ := 1, for i ∈ G ∪ E; x̃ᵢ, for i ∈ L."

**Formalization Note.** Indices are `Fin n` (0-based), `d₁ ≥ ⋯ ≥ dₙ` is `Antitone d`.
"Optimal solution of (1)" is `IsOptimalSolution _ _ 1 _` (γ = 1). The subproblems (1̃) are posed
on the subtypes `{i // 1 < d i}` (= G) and `{i // d i < 1}` (= L) with the restricted diagonal;
because `d` is sorted these are the first `|G|` and the last `|L|` indices, so this is the paper's
reindexing `d̃ᵢ = dᵢ`, `d̃ᵢ = d_{i+|G∪E|}`. `|G ∪ E|` is the number of `i` with `1 ≤ d i`.
In (i) and (iii) the conclusion is stated for **every** optimal solution `x̃` of (1̃) (the paper's
"the" presumes uniqueness, Remark 2.4). In (iii), `s − |G ∪ E|` is natural-number subtraction,
exact because `|G ∪ E| < s`. -/
theorem _root_.solution (n : ℕ) (d : Fin n → ℝ) (hd : Antitone d)
    (hpos : ∀ i, 0 < d i) (s : ℕ) :
    -- (i)
    (s ≤ (Finset.univ.filter fun i => 1 < d i).card →
      ∀ xt : {i : Fin n // 1 < d i} → ℝ,
        IsOptimalSolution (Matrix.diagonal fun i : {i : Fin n // 1 < d i} => d i) s 1 xt →
        IsOptimalSolution (Matrix.diagonal d) s 1
          (fun i => if h : 1 < d i then xt ⟨i, h⟩ else 0)) ∧
    -- (ii)
    ((Finset.univ.filter fun i => 1 < d i).card < s →
      s ≤ (Finset.univ.filter fun i => 1 ≤ d i).card →
      ∀ xt : {i : Fin n // d i = 1} → ℝ, (∀ i, 0 ≤ xt i ∧ xt i ≤ 1) →
        ∑ i, xt i = (s : ℝ) - ((Finset.univ.filter fun i => 1 < d i).card : ℝ) →
        IsOptimalSolution (Matrix.diagonal d) s 1
          (fun i => if 1 < d i then 1 else if h : d i = 1 then xt ⟨i, h⟩ else 0)) ∧
    -- (iii)
    ((Finset.univ.filter fun i => 1 ≤ d i).card < s →
      ∀ xt : {i : Fin n // d i < 1} → ℝ,
        IsOptimalSolution (Matrix.diagonal fun i : {i : Fin n // d i < 1} => d i)
          (s - (Finset.univ.filter fun i => 1 ≤ d i).card) 1 xt →
        IsOptimalSolution (Matrix.diagonal d) s 1
          (fun i => if h : d i < 1 then xt ⟨i, h⟩ else 1)) := by
  classical
  have gain (i) (h : 1 ≤ d i) : 0 ≤ d i^2-1 := by nlinarith [sq_nonneg (d i-1)]
  have loss (i) (h : d i ≤ 1) : d i^2-1 ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hpos i).le zero_le_one)]
  refine ⟨?_,?_,?_⟩
  · intro hs xt hxt
    let G := fun i => 1 < d i
    let X := fun i => if h : G i then xt ⟨i,h⟩ else 0
    have xg (i : {i // G i}) : X i = xt i := dif_pos i.prop
    have xng (i : {i // ¬G i}) : X i = 0 := dif_neg i.prop
    have xs : ∑ i, X i = (s:ℝ) := by rw [←Fintype.sum_subtype_add_sum_subtype G]; simpa [xg,xng] using hxt.1.1
    have xb (i) : 0 ≤ X i ∧ X i ≤ 1 := by dsimp only [X]; split; exact hxt.1.2 _; norm_num
    change IsOptimalSolution _ s 1 X
    refine ⟨⟨xs,xb⟩,?_⟩; intro y hy
    have ys := hy.1; rw [←Fintype.sum_subtype_add_sum_subtype G] at ys
    have ya : 0 ≤ ∑ i : {i // ¬G i}, y i := Finset.sum_nonneg (fun i _ => (hy.2 i).1)
    have cap : (s:ℝ) ≤ ∑ _ : {i // G i}, (1:ℝ) := by simpa [G,Fintype.card_subtype] using (show (s:ℝ) ≤ _ from Nat.cast_le.mpr hs)
    obtain ⟨z,hz,hzs⟩ := interpolate28 (fun i : {i // G i} => y i) (fun _ => 1) s (fun i => (hy.2 i).2) (by linarith) cap
    have zb (i) := And.intro ((hy.2 i.val).1.trans (hz i).1) (hz i).2
    have opt := hxt.2 z ⟨hzs,zb⟩
    rw [score28 _ _ _ (fun i : {i // G i} => hpos i) zb,score28 _ _ _ (fun i : {i // G i} => hpos i) hxt.1.2,EReal.coe_le_coe_iff] at opt
    have better := Finset.sum_le_sum (s:=Finset.univ) (fun (i : {i // G i}) _ => logMono28 (hpos i) (hy.2 i) (mul_le_mul_of_nonneg_left (hz i).1 (gain i i.prop.le)))
    have rest : ∑ i : {i // ¬G i}, Real.log (factor28 (d i) (y i)) ≤ 0 := by
      apply Finset.sum_nonpos; intro i _; apply Real.log_nonpos (factorPos28 (hpos i) (hy.2 i)).le; dsimp [factor28]; linarith [mul_nonpos_of_nonpos_of_nonneg (loss i (le_of_not_gt i.prop)) (hy.2 i).1]
    rw [score28 _ _ _ hpos hy.2,score28 _ _ _ hpos xb,EReal.coe_le_coe_iff,←Fintype.sum_subtype_add_sum_subtype G (fun i => Real.log (factor28 (d i) (y i))),←Fintype.sum_subtype_add_sum_subtype G (fun i => Real.log (factor28 (d i) (X i)))]
    simp only [xg,xng,factor28,mul_zero,add_zero,Real.log_one,Finset.sum_const_zero] at *; linarith
  · intro hs hse xt hb ht
    let X := fun i => if 1<d i then (1:ℝ) else if h : d i=1 then xt ⟨i,h⟩ else 0
    have xb (i) : 0 ≤ X i ∧ X i ≤ 1 := by dsimp only [X]; split; norm_num; split; exact hb _; norm_num
    have id (i) : X i = (if 1<d i then 1 else 0) + (if h : d i=1 then xt ⟨i,h⟩ else 0) := by by_cases h : 1<d i <;> by_cases e : d i=1 <;> simp_all [X]
    have xs : ∑ i, X i = (s:ℝ) := by
      let f := fun i => if h : d i=1 then xt ⟨i,h⟩ else 0
      have fa (i : {i // d i=1}) : f i = xt i := dif_pos i.prop
      have fb (i : {i // ¬d i=1}) : f i = 0 := dif_neg i.prop
      simp_rw [id]; rw [Finset.sum_add_distrib]; simp only [Finset.sum_boole]; rw [←Fintype.sum_subtype_add_sum_subtype (fun i => d i=1) f]; simp [fa,fb,ht]
    change IsOptimalSolution _ s 1 X; refine ⟨⟨xs,xb⟩,?_⟩; intro y hy
    rw [score28 _ _ _ hpos hy.2,score28 _ _ _ hpos xb,EReal.coe_le_coe_iff]; apply mul_le_mul_of_nonneg_left _ (by norm_num); apply Finset.sum_le_sum; intro i _; apply logMono28 (hpos i) (hy.2 i)
    by_cases hi : 1<d i
    · simpa [X,hi] using mul_le_mul_of_nonneg_left (hy.2 i).2 (gain i hi.le)
    · by_cases he : d i=1
      · simp [he]
      · simpa [X,hi,he] using mul_nonpos_of_nonpos_of_nonneg (loss i (le_of_not_gt hi)) (hy.2 i).1
  · intro hs xt hxt
    let L := fun i => d i < 1
    let k := (Finset.univ.filter fun i => 1≤d i).card
    let X := fun i => if h : L i then xt ⟨i,h⟩ else 1
    have kc : (Fintype.card {i // ¬L i}) = k := by simp [L,k,Fintype.card_subtype,not_lt]
    have kb : k ≤ s := hs.le
    have xl (i : {i // L i}) : X i = xt i := dif_pos i.prop
    have xnl (i : {i // ¬L i}) : X i = 1 := dif_neg i.prop
    have xs : ∑ i, X i = (s:ℝ) := by
      rw [←Fintype.sum_subtype_add_sum_subtype L]
      simp only [xl,xnl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,kc]
      have total : ∑ i : {i // L i}, xt i = ((s-k : ℕ) : ℝ) := hxt.1.1
      rw [total,Nat.cast_sub kb]; ring
    have xb (i) : 0 ≤ X i ∧ X i ≤ 1 := by dsimp only [X]; split; exact hxt.1.2 _; norm_num
    change IsOptimalSolution _ s 1 X; refine ⟨⟨xs,xb⟩,?_⟩; intro y hy
    have ys := hy.1; rw [←Fintype.sum_subtype_add_sum_subtype L] at ys
    have ya : ∑ i : {i // ¬L i}, y i ≤ k := by simpa [kc] using (Finset.sum_le_sum (s:=Finset.univ) (fun (i : {i // ¬L i}) _ => (hy.2 i).2))
    obtain ⟨z,hz,hzs⟩ := interpolate28 (fun _ : {i // L i} => 0) (fun i => y i) ((s-k:ℕ):ℝ) (fun i => (hy.2 i).1) (by simp) (by rw [Nat.cast_sub kb]; linarith)
    have zb (i) := And.intro (hz i).1 ((hz i).2.trans (hy.2 i).2)
    have opt := hxt.2 z ⟨hzs,zb⟩
    rw [score28 _ _ _ (fun i : {i // L i} => hpos i) zb,score28 _ _ _ (fun i : {i // L i} => hpos i) hxt.1.2,EReal.coe_le_coe_iff] at opt
    have better := Finset.sum_le_sum (s:=Finset.univ) (fun (i : {i // L i}) _ => logMono28 (hpos i) (hy.2 i) (mul_le_mul_of_nonpos_left (hz i).2 (loss i i.prop.le)))
    have rest := Finset.sum_le_sum (s:=Finset.univ) (fun (i : {i // ¬L i}) _ => logMono28 (hpos i) (hy.2 i) (mul_le_mul_of_nonneg_left (hy.2 i).2 (gain i (le_of_not_gt i.prop))))
    rw [score28 _ _ _ hpos hy.2,score28 _ _ _ hpos xb,EReal.coe_le_coe_iff,←Fintype.sum_subtype_add_sum_subtype L (fun i => Real.log (factor28 (d i) (y i))),←Fintype.sum_subtype_add_sum_subtype L (fun i => Real.log (factor28 (d i) (X i)))]
    simp only [xl,xnl]; linarith

end MaskedLinx
