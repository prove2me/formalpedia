-- Prove2me | solution 1 for WildeQIT.QErasure.tensorPower_antidegradable
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:13:18.396487+00:00
-- url     : https://prove2.me/submissions/57e4b94a-a764-4750-af66-2b9968a0abe9

import Definitions.hex_69.hex_0e.Def_WildeQIT_QErasure_IsAntidegradable
import Definitions.hex_7d.hex_f7.Def_WildeQIT_Degradable_tensorPower
open Matrix WildeQIT WildeQIT.Degradable WildeQIT.QErasure
open scoped ComplexOrder

lemma apply_entry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b)
    (X : Matrix a a ℂ) (y y' : b) :
    N.apply X y y' = ∑ i, ∑ x, ∑ x', N.K i y x * X x x' * star (N.K i y' x') := by
  simp [QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma compl_entry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b)
    (X : Matrix a a ℂ) (f f' : N.ι) :
    complementaryApply N X f f' = ∑ z, ∑ x, ∑ x', N.K f z x * X x x' * star (N.K f' z x') := by
  simp [complementaryApply, partialTraceLeft, isometricExtension, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

def Sf {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b) (y y' : b) (x x' : a) : ℂ :=
  ∑ i, N.K i y x * star (N.K i y' x')

open Classical in
def Tf {a b b' : Type} [Fintype a] [Fintype b] [Fintype b'] [DecidableEq a] [DecidableEq b] (N : QChannel a b) (D : QChannel N.ι b') (y y' : b') (x x' : a) : ℂ :=
  ∑ m, ∑ f, ∑ f', ∑ z, D.K m y f * (N.K f z x * star (N.K f' z x')) * star (D.K m y' f')

lemma S_expand {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b)
    (X : Matrix a a ℂ) (y y' : b) :
    N.apply X y y' = ∑ x, ∑ x', X x x' * Sf N y y' x x' := by
  rw [apply_entry]
  simp only [Sf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sum4_comm {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ d, ∑ a, ∑ b, ∑ c, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, g a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sum3_cyc {Z X X' : Type} [Fintype Z] [Fintype X] [Fintype X'] (h : Z → X → X' → ℂ) :
    ∑ z, ∑ x, ∑ x', h z x x' = ∑ x, ∑ x', ∑ z, h z x x' := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma sum6 {M F F' Z X X' : Type} [Fintype M] [Fintype F] [Fintype F'] [Fintype Z] [Fintype X]
    [Fintype X'] (g : M → F → F' → Z → X → X' → ℂ) :
    ∑ m, ∑ f, ∑ f', ∑ z, ∑ x, ∑ x', g m f f' z x x' =
      ∑ x, ∑ x', ∑ m, ∑ f, ∑ f', ∑ z, g m f f' z x x' := by
  calc _ = ∑ m, ∑ f, ∑ f', ∑ x, ∑ x', ∑ z, g m f f' z x x' :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun f _ =>
          Finset.sum_congr rfl fun f' _ => sum3_cyc _
    _ = ∑ x, ∑ m, ∑ f, ∑ f', ∑ x', ∑ z, g m f f' z x x' :=
        sum4_comm (fun m f f' x => ∑ x', ∑ z, g m f f' z x x')
    _ = _ := Finset.sum_congr rfl fun x _ => sum4_comm (fun m f f' x' => ∑ z, g m f f' z x x')

open Classical in
lemma T_expand {a b b' : Type} [Fintype a] [Fintype b] [Fintype b'] [DecidableEq a] [DecidableEq b] (N : QChannel a b) (D : QChannel N.ι b')
    (X : Matrix a a ℂ) (y y' : b') :
    D.apply (complementaryApply N X) y y' = ∑ x, ∑ x', X x x' * Tf N D y y' x x' := by
  rw [apply_entry]
  simp only [Tf, compl_entry, Finset.mul_sum, Finset.sum_mul]
  rw [sum6]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun z _ => ?_
  ring

open Classical in
lemma TS_eq {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : QChannel a b) (D : QChannel N.ι b)
    (h : ∀ ρ : Matrix a a ℂ, IsDensityOperator ρ → D.apply (complementaryApply N ρ) = N.apply ρ)
    (y y' : b) (x0 x1 : a) : Tf N D y y' x0 x1 = Sf N y y' x0 x1 := by
  set G : a → a → ℂ := fun x x' => Tf N D y y' x x' - Sf N y y' x x' with hG
  have H : ∀ (w : a → ℂ) (r : ℝ), 0 < r → ∑ p, w p * star (w p) = (r : ℂ) →
      ∑ p, ∑ q, w p * star (w q) * G p q = 0 := by
    intro w r hr hw
    have hd : IsDensityOperator (((r⁻¹ : ℝ) : ℂ) • vecMulVec w (star w)) := by
      refine ⟨(posSemidef_vecMulVec_self_star w).smul ?_, ?_⟩
      · exact Complex.zero_le_real.2 (inv_nonneg.2 hr.le)
      · rw [Matrix.trace_smul, Matrix.trace_vecMulVec]
        simp only [dotProduct, Pi.star_apply] at hw ⊢
        rw [hw]
        simp [smul_eq_mul, hr.ne']
    have := congrFun (congrFun (h _ hd) y) y'
    rw [T_expand, S_expand] at this
    have e : ∑ p, ∑ q, (((r⁻¹ : ℝ) : ℂ) • vecMulVec w (star w)) p q * G p q = 0 := by
      simp only [hG, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
    have h2 : ∑ p, ∑ q, ((r⁻¹ : ℝ) : ℂ) * (w p * star (w q) * G p q) = 0 := by
      rw [← e]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp [vecMulVec_apply, mul_assoc]
    simp only [← Finset.mul_sum] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by simpa using hr.ne')
    · exact h3
  have hdiag : ∀ p : a, G p p = 0 := by
    intro p
    have := H (Pi.single p 1) 1 one_pos (by simp [Pi.single_apply])
    simpa [Pi.single_apply] using this
  have key : ∀ p q : a, p ≠ q → G p q = 0 := by
    intro p q hpq
    have S2 : ∀ F : a → ℂ, (∀ c, c ≠ p → c ≠ q → F c = 0) → ∑ x, F x = F p + F q := fun F hF =>
      Finset.sum_eq_add p q hpq (fun c _ hc => hF c hc.1 hc.2) (by simp) (by simp)
    have H2 : ∀ u v : ℂ, u * star u + v * star v = 2 →
        u * star u * G p p + u * star v * G p q + (v * star u * G q p + v * star v * G q q) = 0 := by
      intro u v huv
      set w : a → ℂ := Pi.single p u + Pi.single q v with hw
      have hwp : w p = u := by simp [hw, Pi.single_apply, hpq.symm]
      have hwq : w q = v := by simp [hw, Pi.single_apply, hpq]
      have hwc : ∀ c, c ≠ p → c ≠ q → w c = 0 := by
        intro c h1 h2; simp [hw, Pi.single_apply, h1, h2]
      have := H w 2 (by norm_num) (by
        rw [S2 _ (fun c h1 h2 => by simp [hwc c h1 h2]), hwp, hwq]
        simpa using huv)
      have inner : ∀ x, ∑ q', w x * star (w q') * G x q' =
          w x * star (w p) * G x p + w x * star (w q) * G x q := fun x =>
        S2 _ (fun c h1 h2 => by simp [hwc c h1 h2])
      rw [S2 _ (fun c h1 h2 => by simp [hwc c h1 h2]), inner, inner, hwp, hwq] at this
      exact this
    have h1 := H2 1 1 (by simp; norm_num)
    have h2 := H2 1 Complex.I (by simp [Complex.conj_I]; norm_num)
    simp only [hdiag, Complex.star_def, Complex.conj_I, map_one, mul_zero, one_mul, mul_one, add_zero, zero_add,
      Complex.I_mul_I] at h1 h2
    have h3 : (2 * Complex.I) * G p q = 0 := by linear_combination Complex.I * h1 - h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (by simp)
    · exact h4
  by_cases hx : x0 = x1
  · subst hx
    have := hdiag x0
    simp only [hG] at this
    exact sub_eq_zero.1 this
  · have := key x0 x1 hx
    simp only [hG] at this
    exact sub_eq_zero.1 this

lemma sum4_prod {n : ℕ} {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
    (g : Fin n → A → B → C → E → ℂ) :
    ∑ m : Fin n → A, ∑ f : Fin n → B, ∑ f' : Fin n → C, ∑ z : Fin n → E,
      ∏ k, g k (m k) (f k) (f' k) (z k) = ∏ k, ∑ m, ∑ f, ∑ f', ∑ z, g k m f f' z := by
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma Sf_tensor {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b) (n : ℕ)
    (y y' : Fin n → b) (x x' : Fin n → a) :
    Sf (tensorPower N n) y y' x x' = ∏ k, Sf N (y k) (y' k) (x k) (x' k) := by
  simp only [Sf, tensorPower, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

def recast {a b : Type} [Fintype a] [Fintype b] (i1 i2 : DecidableEq a)
    (c : @QChannel a b _ _ i1) : @QChannel a b _ _ i2 :=
  @QChannel.mk a b _ _ i2 (@QChannel.ι a b _ _ i1 c) (@QChannel.instFintype a b _ _ i1 c)
    (@QChannel.K a b _ _ i1 c)
    (by obtain rfl := Subsingleton.elim i1 i2; exact @QChannel.complete a b _ _ i1 c)

open Classical in
lemma Tf_tensor {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (N : QChannel a b)
    (D : QChannel N.ι b) (n : ℕ)
    (y y' : Fin n → b) (x x' : Fin n → a) :
    Tf (tensorPower N n) (recast _ _ (tensorPower D n)) y y' x x' = ∏ k, Tf N D (y k) (y' k) (x k) (x' k) := by
  simp only [Tf, tensorPower, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  simp only [recast, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  exact sum4_prod (fun k m f f' z => D.K m (y k) f * (N.K f z (x k) * star (N.K f' z (x' k))) * star (D.K m (y' k) f'))

theorem solution {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : QChannel a b) (hN : IsAntidegradable N) (n : ℕ) :
    IsAntidegradable (WildeQIT.Degradable.tensorPower N n) := by
  classical
  obtain ⟨D, hD⟩ := hN
  refine ⟨recast _ _ (tensorPower D n), fun ρ _ => ?_⟩
  ext y y'
  rw [T_expand, S_expand]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [Tf_tensor, Sf_tensor]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  exact TS_eq N D hD _ _ _ _
