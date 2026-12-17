-- Prove2me | solution 1 for OracleDistill.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:44:53.954214+00:00
-- url     : https://prove2.me/submissions/5cc9c150-df2b-40e9-8814-febf76aee5e1

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace A8Lemma11

variable {n m L : ℕ}

/-- The factor of block `l` of a branch vector. -/
noncomputable def blk (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (b : Bool) : Bits n × Bits m → ℂ :=
  if b then beta1 Θs f x τl else beta0 Θs f x τl

lemma branchVec_eq (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (h : Fin L → Bool) (F : Full n m L) :
    branchVec Θs f x y τ h F = if F.1.2 = x ∧ F.2.2 = y then
      ∏ l, blk Θs f x (τ l) (h l) (F.1.1 l, F.2.1 l) else 0 := by
  unfold branchVec blk
  rfl

/-- A sum over the stage 2 space of a function supported on the data value `(x, y)` and of
product form over the blocks factorizes. -/
lemma sum_factor {R : Type*} [CommSemiring R] (x : Bits n) (y : Bits m)
    (g : Fin L → Bits n × Bits m → R) :
    (∑ F : Full n m L, if F.1.2 = x ∧ F.2.2 = y then ∏ l, g l (F.1.1 l, F.2.1 l) else 0) =
      ∏ l, ∑ zw : Bits n × Bits m, g l zw := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · trans ∑ qi : QI n L, ∏ l, ∑ w : Bits m, g l (qi l, w)
    · apply Finset.sum_congr rfl
      intro qi _
      rw [Fintype.prod_sum (fun (l : Fin L) (w : Bits m) => g l (qi l, w))]
      apply Finset.sum_congr rfl
      intro qr _
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · rw [← Fintype.prod_sum (fun (l : Fin L) (z : Bits n) => ∑ w : Bits m, g l (z, w))]
      try (apply Finset.prod_congr rfl; intro l _; rw [Fintype.sum_prod_type])
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro qi _
    apply Finset.sum_eq_zero
    intro qr _
    apply Finset.sum_eq_zero
    intro dr _
    simp [hb]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

lemma beta1_ne {Θs : Bits n → ℂ} {f : Bits n → Bits m} {x : Bits n} {τl : Bits m}
    {zw : Bits n × Bits m} (h : beta1 Θs f x τl zw ≠ 0) : zw.1 = x := by
  by_contra hz
  apply h
  simp [beta1, hz]

lemma beta0_x (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m)
    (w : Bits m) : beta0 Θs f x τl (x, w) = 0 := by
  simp [beta0]

lemma norm_sgn {k : ℕ} (a z : Bits k) : ‖sgn a z‖ = 1 := by
  simp [sgn]

lemma norm_plus_sq (k : ℕ) (w : Bits k) : ‖plusState k w‖ ^ 2 = (1 / 2 : ℝ) ^ k := by
  simp only [plusState, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, ← pow_mul]
  rw [mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma sum_plus (k : ℕ) : ∑ _w : Bits k, (1 / 2 : ℝ) ^ k = 1 := by
  rw [Finset.sum_const, Finset.card_univ]
  simp [Fintype.card_fun, Fintype.card_bool]

lemma xorB_xorB (y x : Bits n) : xorB (xorB y x) x = y := by
  funext i
  unfold xorB
  cases y i <;> cases x i <;> rfl

/-- Translation by `x` on bitstrings. -/
def xorEquiv (x : Bits n) : Bits n ≃ Bits n where
  toFun z := xorB z x
  invFun z := xorB z x
  left_inv z := xorB_xorB z x
  right_inv z := xorB_xorB z x

lemma xorB_self (x : Bits n) : xorB x x = zeroB n := by
  funext i
  unfold xorB zeroB
  cases x i <;> rfl

lemma norm_beta1 (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (τl : Bits m) :
    ∑ zw : Bits n × Bits m, ‖beta1 Θs f x τl zw‖ ^ 2 = matchedPower Θs := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [beta1, if_true, norm_mul, mul_pow, norm_sgn, one_pow, mul_one, norm_plus_sq]
    rw [← Finset.mul_sum, sum_plus, mul_one]
    rfl
  · intro z _ hz
    simp [beta1, hz]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma norm_beta0 (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (f : Bits n → Bits m) (x : Bits n)
    (τl : Bits m) :
    ∑ zw : Bits n × Bits m, ‖beta0 Θs f x τl zw‖ ^ 2 = 1 - matchedPower Θs := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ z : Bits n, ∑ w : Bits m, ‖beta0 Θs f x τl (z, w)‖ ^ 2 =
      if z = x then 0 else ‖Θs (xorB z x)‖ ^ 2 := by
    intro z
    by_cases hz : z = x
    · simp [beta0, hz]
    · simp only [beta0, hz, if_false, norm_mul, mul_pow, norm_sgn, one_pow, one_mul,
        norm_plus_sq, queryState]
      rw [← Finset.mul_sum, sum_plus, mul_one]
  simp_rw [h1]
  have h2 : ∑ z : Bits n, ‖Θs (xorB z x)‖ ^ 2 = 1 := by
    rw [← hΘ]
    exact Equiv.sum_comp (xorEquiv x) (fun y => ‖Θs y‖ ^ 2)
  have h3 : ∀ z, (if z = x then (0 : ℝ) else ‖Θs (xorB z x)‖ ^ 2) =
      ‖Θs (xorB z x)‖ ^ 2 - (if z = x then ‖Θs (xorB z x)‖ ^ 2 else 0) := by
    intro z
    split_ifs <;> simp
  simp_rw [h3]
  rw [Finset.sum_sub_distrib, h2, Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ x),
    xorB_self]
  rfl


lemma sgn_prod {k : ℕ} (a z : Bits k) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn dotB
  rw [← Finset.prod_const, Finset.prod_filter]

lemma sgn_flip {k : ℕ} (c w : Bits k) (j : Fin k) :
    sgn c (Function.update w j (!w j)) = (if c j = true then -1 else 1) * sgn c w := by
  rw [sgn_prod, sgn_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => if (c i && w i) = true then (-1 : ℂ) else 1)
      (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j,
      (if (c i && Function.update w j (!w j) i) = true then (-1 : ℂ) else 1) =
      ∏ i ∈ Finset.univ.erase j, (if (c i && w i) = true then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  cases c j <;> cases w j <;> simp

/-- Flip the `j`-th response qubit of block `l`. -/
def flipF (l : Fin L) (j : Fin m) (F : Full n m L) : Full n m L :=
  (F.1, (Function.update F.2.1 l (Function.update (F.2.1 l) j (!(F.2.1 l j))), F.2.2))

lemma flipF_ne (l : Fin L) (j : Fin m) (F : Full n m L) : flipF l j F ≠ F := by
  intro h
  have := congrArg (fun G : Full n m L => G.2.1 l j) h
  simp [flipF] at this

lemma respProj_mulVec (l : Fin L) (j : Fin m) (v : Full n m L → ℂ) (F : Full n m L) :
    (respProj l j *ᵥ v) F =
      if F.1.1 l = F.1.2 then (1 / 2 : ℂ) * (v F - v (flipF l j F)) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hF : F.1.1 l = F.1.2
  · rw [if_pos hF, Finset.sum_eq_add F (flipF l j F) (flipF_ne l j F).symm]
    · have h1 : respProj l j F F = 1 / 2 := by
        have hc : (F.1 = F.1 ∧ F.2.2 = F.2.2 ∧ F.1.1 l = F.1.2 ∧
            ∀ l' j', (l', j') ≠ (l, j) → F.2.1 l' j' = F.2.1 l' j') :=
          ⟨rfl, rfl, hF, fun _ _ _ => rfl⟩
        simp only [respProj, Matrix.of_apply]
        rw [if_pos (by simp [hF])]
        cases F.2.1 l j <;> norm_num
      have h2 : respProj l j F (flipF l j F) = -(1 / 2) := by
        simp only [respProj, Matrix.of_apply]
        rw [if_pos]
        · simp only [flipF, Function.update_self]
          cases F.2.1 l j <;> norm_num
        · refine ⟨rfl, rfl, hF, ?_⟩
          intro l' j' hne
          simp only [flipF]
          by_cases hl : l' = l
          · subst hl
            have hj : j' ≠ j := fun hj => hne (by rw [hj])
            rw [Function.update_self, Function.update_of_ne hj]
          · rw [Function.update_of_ne hl]
      rw [h1, h2]
      ring
    · intro c _ hc
      have h0 : respProj l j F c = 0 := by
        simp only [respProj, Matrix.of_apply]
        rw [if_neg]
        rintro ⟨h1, h2, _, h4⟩
        by_cases hb : c.2.1 l j = F.2.1 l j
        · apply hc.1
          have h5 : c.2.1 = F.2.1 := by
            funext l' j'
            by_cases hlj : (l', j') = (l, j)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlj
              exact hb
            · exact (h4 l' j' hlj).symm
          exact Prod.ext h1.symm (Prod.ext h5 h2.symm)
        · apply hc.2
          have h5 : c.2.1 = Function.update F.2.1 l (Function.update (F.2.1 l) j (!(F.2.1 l j))) := by
            funext l' j'
            by_cases hl : l' = l
            · subst hl
              by_cases hj : j' = j
              · subst hj
                rw [Function.update_self, Function.update_self]
                cases h6 : c.2.1 l' j' <;> cases h7 : F.2.1 l' j' <;> simp_all
              · rw [Function.update_self, Function.update_of_ne hj]
                exact (h4 l' j' (fun h => hj (Prod.mk.inj h).2)).symm
            · rw [Function.update_of_ne hl]
              exact (h4 l' j' (fun h => hl (Prod.mk.inj h).1)).symm
          exact Prod.ext h1.symm (Prod.ext h5 h2.symm)
      rw [h0, zero_mul]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  · rw [if_neg hF]
    apply Finset.sum_eq_zero
    intro c _
    simp [respProj, hF]

lemma resp_branch (Θs : Bits n → ℂ) (f : Bits n → Bits m) (x : Bits n) (y : Bits m)
    (τ : Fin L → Bits m) (l : Fin L) (j : Fin m) (h : Fin L → Bool) (F : Full n m L) :
    (respProj l j *ᵥ branchVec Θs f x y τ h) F =
      (if h l = true ∧ xor (τ l j) (f x j) = true then 1 else 0) *
        branchVec Θs f x y τ h F := by
  rw [respProj_mulVec]
  obtain ⟨⟨qi, di⟩, ⟨qr, dr⟩⟩ := F
  simp only [branchVec_eq, flipF]
  by_cases hd : di = x ∧ dr = y
  · simp only [if_pos hd]
    obtain ⟨rfl, rfl⟩ := hd
    set R := ∏ l' ∈ Finset.univ.erase l, blk Θs f di (τ l') (h l') (qi l', qr l') with hR
    have hP : ∏ l', blk Θs f di (τ l') (h l') (qi l', qr l') =
        blk Θs f di (τ l) (h l) (qi l, qr l) * R :=
      (Finset.mul_prod_erase _ (fun l' => blk Θs f di (τ l') (h l') (qi l', qr l'))
        (Finset.mem_univ l)).symm
    have hP' : ∏ l', blk Θs f di (τ l') (h l')
        (qi l', Function.update qr l (Function.update (qr l) j (!qr l j)) l') =
        blk Θs f di (τ l) (h l) (qi l, Function.update (qr l) j (!qr l j)) * R := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro l' hl'
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
    rw [hP, hP']
    cases hl : h l
    · -- a mismatched block: `β₀` vanishes at index `x`
      simp only [blk, if_false, Bool.false_eq_true, false_and, zero_mul]
      split_ifs with hq
      · rw [hq, beta0_x, beta0_x]
        ring
      · rfl
    · -- a matched block: the projector acts by `[c_j = 1]`
      simp only [blk, if_true, true_and]
      split_ifs with hq hc hc
      · simp only [beta1, sgn_flip]
        have : xor (f di j) (τ l j) = true := by rw [Bool.xor_comm]; exact hc
        simp only [xorB, this, if_true, plusState]
        ring
      · simp only [beta1, sgn_flip]
        have : xor (f di j) (τ l j) = false := by
          rw [Bool.xor_comm]; simpa using hc
        simp only [xorB, this, plusState, Bool.false_eq_true, if_false]
        ring
      · have : beta1 Θs f di (τ l) (qi l, qr l) = 0 := by
          simp only [beta1]
          rw [if_neg (by simpa using hq)]
          ring
        rw [this]
        ring
      · simp
  · simp only [if_neg hd]
    split_ifs <;> ring

end A8Lemma11

open A8Lemma11 in
/-- **Lemma 11** (Branch vectors; arXiv:2609.31596v1, Lemma 11, p. 39). The branch vectors `|B_h⟩`
(Eq. (B30)) of the hit patterns `h ∈ {0,1}^L` are pairwise orthogonal, have squared norms
`η^{|h|}(1-η)^{L-|h|}` with `η = |⟨0^n|Θ_s⟩|²`, and are eigenvectors of every response count `W_j` with
eigenvalue `W_j(h)` (Eq. (B31)). -/
theorem solution {n m L : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (f : Bits n → Bits m)
    (x : Bits n) (y : Bits m) (τ : Fin L → Bits m) :
    (∀ h h' : Fin L → Bool, h ≠ h' →
      ip (branchVec Θs f x y τ h) (branchVec Θs f x y τ h') = 0) ∧
    (∀ h : Fin L → Bool, vnorm (branchVec Θs f x y τ h) ^ 2 =
      matchedPower Θs ^ weight h * (1 - matchedPower Θs) ^ (L - weight h)) ∧
    (∀ (j : Fin m) (h : Fin L → Bool), respCountOp j *ᵥ branchVec Θs f x y τ h =
      (branchCount f x τ h j : ℂ) • branchVec Θs f x y τ h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h h' hne
    have hip : ip (branchVec Θs f x y τ h) (branchVec Θs f x y τ h') =
        ∏ l, ∑ zw, star (blk Θs f x (τ l) (h l) zw) * blk Θs f x (τ l) (h' l) zw := by
      rw [← sum_factor x y]
      unfold ip
      apply Finset.sum_congr rfl
      intro F _
      rw [branchVec_eq, branchVec_eq]
      split_ifs <;> simp [star_prod, Finset.prod_mul_distrib]
    rw [hip]
    obtain ⟨l, hl⟩ : ∃ l, h l ≠ h' l := by
      by_contra hc
      push_neg at hc
      exact hne (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    apply Finset.sum_eq_zero
    intro zw _
    obtain ⟨z, w⟩ := zw
    by_cases hz : z = x
    · subst hz
      cases h1 : h l <;> cases h2 : h' l <;> simp_all [blk, beta0_x]
    · have hb1 : beta1 Θs f x (τ l) (z, w) = 0 := by
        by_contra hb
        exact hz (beta1_ne hb)
      cases h1 : h l <;> cases h2 : h' l <;> simp_all [blk]
  · intro h
    unfold vnorm
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
    have hn : ∑ F, ‖branchVec Θs f x y τ h F‖ ^ 2 =
        ∏ l, ∑ zw, ‖blk Θs f x (τ l) (h l) zw‖ ^ 2 := by
      rw [← sum_factor x y]
      apply Finset.sum_congr rfl
      intro F _
      rw [branchVec_eq]
      split_ifs <;> simp [norm_prod, Finset.prod_pow]
    rw [hn]
    have hb : ∀ l, ∑ zw, ‖blk Θs f x (τ l) (h l) zw‖ ^ 2 =
        if h l = true then matchedPower Θs else 1 - matchedPower Θs := by
      intro l
      cases hl : h l
      · simp only [blk, if_false, Bool.false_eq_true]
        exact norm_beta0 Θs hΘ f x (τ l)
      · simp only [blk, if_true]
        exact norm_beta1 Θs f x (τ l)
    simp_rw [hb]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun l : Fin L => h l = true)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hw : weight h = (Finset.univ.filter fun l : Fin L => h l = true).card := rfl
    congr 2
    omega
  · intro j h
    funext F
    unfold respCountOp
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    simp_rw [resp_branch]
    rw [← Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_boole]
    rfl
