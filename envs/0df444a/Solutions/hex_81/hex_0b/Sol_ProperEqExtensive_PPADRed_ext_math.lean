-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.ext_math
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:57:07.800049+00:00
-- url     : https://prove2.me/submissions/db74002c-8f3a-49e2-91c9-ca7ca90c3f5a

import Mathlib
import Theorems.hex_ed.hex_b3.Thm_ProperEqExtensive_PPADRed_intpoly_no_small_root
import Theorems.hex_27.hex_3d.Thm_ProperEqExtensive_PPADRed_intpoly_sign_const
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Definitions.hex_59.hex_3d.Def_ProperEqExtensive_PPADRed_Ext
import Theorems.hex_d8.hex_9d.Thm_ProperEqExtensive_PPADRed_ratRound_spec
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

section
open Polynomial

namespace ProperEqExtensive.PPADRed.K2

noncomputable def l1 (p : ℤ[X]) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem l1_nonneg (p : ℤ[X]) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_eq_of_sub (p : ℤ[X]) (S : Finset ℕ) (hS : p.support ⊆ S) :
    l1 p = ∑ i ∈ S, |p.coeff i| := by
  unfold l1
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.1 hi, abs_zero]

theorem coeff_le_l1 (p : ℤ[X]) (i : ℕ) : |p.coeff i| ≤ l1 p := by
  by_cases h : i ∈ p.support
  · exact Finset.single_le_sum (f := fun i => |p.coeff i|) (fun _ _ => abs_nonneg _) h
  · rw [Polynomial.notMem_support_iff.1 h, abs_zero]; exact l1_nonneg p

theorem l1_zero : l1 0 = 0 := by simp [l1]

theorem l1_add (p q : ℤ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  have h1 := l1_eq_of_sub (p + q) (p.support ∪ q.support) Polynomial.support_add
  have h2 := l1_eq_of_sub p (p.support ∪ q.support) Finset.subset_union_left
  have h3 := l1_eq_of_sub q (p.support ∪ q.support) Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem l1_neg (p : ℤ[X]) : l1 (-p) = l1 p := by
  unfold l1; rw [Polynomial.support_neg]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_neg, abs_neg]

theorem l1_sub (p q : ℤ[X]) : l1 (p - q) ≤ l1 p + l1 q := by
  rw [sub_eq_add_neg]; exact (l1_add _ _).trans (by rw [l1_neg])

theorem l1_monomial (n : ℕ) (a : ℤ) : l1 (monomial n a) = |a| := by
  rw [l1_eq_of_sub _ {n} (Polynomial.support_monomial_subset n a), Finset.sum_singleton,
    Polynomial.coeff_monomial, if_pos rfl]

theorem l1_C (a : ℤ) : l1 (C a) = |a| := by
  rw [← Polynomial.monomial_zero_left, l1_monomial]

theorem l1_C_mul_X_pow (a : ℤ) (n : ℕ) : l1 (C a * X ^ n) = |a| := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, l1_monomial]

theorem l1_sum {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) :=
  Finset.le_sum_of_subadditive l1 (by rw [l1_zero]) l1_add s f

theorem l1_mul (p q : ℤ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  conv_lhs => rw [Polynomial.as_sum_support p, Polynomial.as_sum_support q, Finset.sum_mul_sum]
  refine (l1_sum _ _).trans ?_
  unfold l1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (l1_sum _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.monomial_mul_monomial, l1_monomial, abs_mul]

theorem l1_prod {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) : l1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, l1_C]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1_mul _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

theorem l1_units_smul (u : ℤˣ) (p : ℤ[X]) : l1 (u • p) ≤ l1 p := by
  rw [Units.smul_def, Polynomial.smul_eq_C_mul]
  refine (l1_mul _ _).trans ?_
  rw [l1_C]
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem l1_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ[X]) (B : ℤ)
    (hB : ∀ i j, l1 (M i j) ≤ B) :
    l1 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine (l1_sum _ _).trans ?_
  have h1 : ∀ σ : Equiv.Perm n, l1 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ B ^ Fintype.card n := by
    intro σ
    refine (l1_units_smul _ _).trans ((l1_prod _ _).trans ?_)
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => l1_nonneg _) (fun i _ => hB _ _)
  refine (Finset.sum_le_sum fun σ _ => h1 σ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end ProperEqExtensive.PPADRed.K2
end

section
open Polynomial Filter Topology

namespace ProperEqExtensive.PPADRed.K2

noncomputable def ev (t : ℝ) : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) t

theorem ev_apply (t : ℝ) (p : ℤ[X]) : ev t p = ∑ i ∈ p.support, (p.coeff i : ℝ) * t ^ i := by
  show eval₂ _ t p = _
  rw [eval₂_eq_sum, sum_def]; rfl

theorem ev_eq_map (t : ℝ) (p : ℤ[X]) : ev t p = (p.map (Int.castRingHom ℝ)).eval t := by
  rw [eval_map]; rfl

theorem ev_C (t : ℝ) (a : ℤ) : ev t (C a) = a := by
  show eval₂ _ t (C a) = _; rw [eval₂_C]; rfl

theorem ev_X (t : ℝ) : ev t X = t := by
  show eval₂ _ t X = _; rw [eval₂_X]

theorem ev_tail (p : ℤ[X]) (k : ℕ) (hk : ∀ i < k, p.coeff i = 0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : |ev t p| ≤ t ^ k * l1 p := by
  rw [ev_apply, l1, Int.cast_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hik : k ≤ i := by
    by_contra h; exact (mem_support_iff.1 hi) (hk i (by omega))
  rw [abs_mul, abs_pow, abs_of_nonneg ht0, Int.cast_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0 ht1 hik) (abs_nonneg _)

theorem ev_lead (p : ℤ[X]) (k : ℕ) (hk : ∀ i < k, p.coeff i = 0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : |ev t p - p.coeff k * t ^ k| ≤ t ^ (k + 1) * (2 * l1 p) := by
  set q := p - C (p.coeff k) * X ^ k with hq
  have hqc : ∀ i < k + 1, q.coeff i = 0 := by
    intro i hi
    rw [hq, coeff_sub, coeff_C_mul_X_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [hk i h, if_neg (by omega)]; simp
    · rw [if_pos h, h]; simp
  have hev : ev t q = ev t p - p.coeff k * t ^ k := by
    rw [hq, map_sub, map_mul, map_pow, ev_C, ev_X]
  have hl : l1 q ≤ 2 * l1 p := by
    refine (l1_sub _ _).trans ?_
    rw [l1_C_mul_X_pow]; linarith [coeff_le_l1 p k]
  rw [← hev]
  refine (ev_tail q (k + 1) hqc t ht0 ht1).trans ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (pow_nonneg ht0 _)

end ProperEqExtensive.PPADRed.K2
end

section
open Polynomial Filter Topology

namespace ProperEqExtensive.PPADRed.K2

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]

theorem ext_kernel (A : R → ι → ℝ) (β : R → ℝ) (z : ι → ℝ)
    (hz : z ∈ Set.extremePoints ℝ {x : ι → ℝ | ∀ r, ∑ c, A r c * x c ≤ β r}) :
    ∀ v : ι → ℝ, (∀ r, ∑ c, A r c * z c = β r → ∑ c, A r c * v c = 0) → v = 0 := by
  intro v hv
  rw [mem_extremePoints] at hz
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (∀ r, ∑ c, A r c * (z + s • v) c ≤ β r) ∧
      (∀ r, ∑ c, A r c * (z - s • v) c ≤ β r) := by
    have hall : ∀ r, ∀ᶠ s in 𝓝 (0 : ℝ),
        ∑ c, A r c * (z + s • v) c ≤ β r ∧ ∑ c, A r c * (z - s • v) c ≤ β r := by
      intro r
      have e1 : ∀ s : ℝ, ∑ c, A r c * (z + s • v) c = ∑ c, A r c * z c + s * ∑ c, A r c * v c := by
        intro s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
      have e2 : ∀ s : ℝ, ∑ c, A r c * (z - s • v) c = ∑ c, A r c * z c - s * ∑ c, A r c * v c := by
        intro s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
      simp only [e1, e2]
      rcases (hz.1 r).lt_or_eq with hlt | heq
      · have h1 : Tendsto (fun s : ℝ => ∑ c, A r c * z c + s * ∑ c, A r c * v c) (𝓝 0)
            (𝓝 (∑ c, A r c * z c)) := by
          have := ((continuous_id.mul continuous_const).tendsto (0:ℝ)).const_add
            (∑ c, A r c * z c) (f := fun s : ℝ => s * ∑ c, A r c * v c)
          simpa using this
        have h2 : Tendsto (fun s : ℝ => ∑ c, A r c * z c - s * ∑ c, A r c * v c) (𝓝 0)
            (𝓝 (∑ c, A r c * z c)) := by
          have := (tendsto_const_nhds (x := ∑ c, A r c * z c)).sub
            ((continuous_id.mul continuous_const).tendsto (0:ℝ) (f := fun s : ℝ => s * ∑ c, A r c * v c))
          simpa using this
        exact ((h1.eventually (gt_mem_nhds hlt)).and (h2.eventually (gt_mem_nhds hlt))).mono
          fun s hs => ⟨hs.1.le, hs.2.le⟩
      · exact Eventually.of_forall fun s => by rw [hv r heq]; simp [heq]
    exact (eventually_all.2 hall).mono fun s hs => ⟨fun r => (hs r).1, fun r => (hs r).2⟩
  obtain ⟨s, hs, hspos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  have hmid : z ∈ openSegment ℝ (z - s • v) (z + s • v) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      ext c; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
  have := (hz.2 _ hs.2 _ hs.1 hmid).2
  have h0 : s • v = 0 := by
    have := congrArg (fun w => w - z) this; simpa using this
  exact (smul_eq_zero.1 h0).resolve_left (ne_of_gt hspos)

theorem gram (B : Finset R) (A : R → ι → ℝ) (β : R → ℝ) (z : ι → ℝ)
    (hact : ∀ r ∈ B, ∑ c, A r c * z c = β r)
    (hker : ∀ v : ι → ℝ, (∀ r ∈ B, ∑ c, A r c * v c = 0) → v = 0) :
    let G : Matrix ι ι ℝ := fun c d => ∑ r ∈ B, A r c * A r d
    let h : ι → ℝ := fun c => ∑ r ∈ B, A r c * β r
    G.det ≠ 0 ∧ ∀ c, G.det * z c = (G.updateCol c h).det := by
  intro G h
  have hGz : G.mulVec z = h := by
    funext c
    simp only [Matrix.mulVec, dotProduct, G, h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← hact r hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hdet : G.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    apply hv0
    apply hker
    have hq : ∑ r ∈ B, (∑ c, A r c * v c) ^ 2 = 0 := by
      have : ∑ c, v c * (G.mulVec v) c = ∑ r ∈ B, (∑ c, A r c * v c) ^ 2 := by
        have e1 : ∀ c, v c * (G.mulVec v) c = ∑ r ∈ B, ∑ d, A r c * v c * (A r d * v d) := by
          intro c
          simp only [Matrix.mulVec, dotProduct, G, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => by ring
        simp_rw [e1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum]
      rw [← this, hGv]; simp
    intro r hr
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (∑ c, A r c * v c))).1 hq r hr
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  refine ⟨hdet, fun c => ?_⟩
  have hc : G.det • z = Matrix.cramer G h := by
    by_contra hne
    have : G.mulVec (G.det • z - Matrix.cramer G h) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hGz, Matrix.mulVec_cramer, sub_self]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, sub_ne_zero.2 hne, this⟩)
  have := congrFun hc c
  simpa [Matrix.cramer_apply] using this

theorem sign_transfer (a b a' b' : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h1 : 0 < a ↔ 0 < a') (h2 : 0 < b ↔ 0 < b') (h : 0 ≤ a / b) : 0 ≤ a' / b' := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · have : a' < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (h1.2 h) (not_lt.2 ha.le)) ha'
    have : b' < 0 := lt_of_le_of_ne (not_lt.1 fun h => absurd (h2.2 h) (not_lt.2 hb.le)) hb'
    exact (div_pos_of_neg_of_neg ‹a' < 0› this).le
  · exact absurd h (not_le.2 (div_neg_of_neg_of_pos ha hb))
  · exact absurd h (not_le.2 (div_neg_of_pos_of_neg ha hb))
  · exact (div_pos (h1.1 ha) (h2.1 hb)).le

def rowsSet (Ap : R → ι → ℤ[X]) (bp : R → ℤ[X]) (t : ℝ) : Set (ι → ℝ) :=
  {x | ∀ r, ∑ c, ev t (Ap r c) * x c ≤ ev t (bp r)}

end ProperEqExtensive.PPADRed.K2
end

section
open Polynomial Filter Topology

namespace ProperEqExtensive.PPADRed.K2

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R]

theorem coeff_le_of_l1 (p : ℤ[X]) (H : ℕ) (h : l1 p ≤ H) (i : ℕ) : |p.coeff i| ≤ (H : ℤ) :=
  (coeff_le_l1 p i).trans h

theorem lead_lower (p : ℤ[X]) (hp : p ≠ 0) (H : ℕ) (hH : l1 p ≤ H) (t : ℝ) (ht0 : 0 < t)
    (ht : 4 * t * H ≤ 1) : t ^ p.natTrailingDegree / 2 ≤ |ev t p| := by
  set k := p.natTrailingDegree
  have hk : ∀ i < k, p.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hck : p.coeff k ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hp
  have hc1 : (1 : ℝ) ≤ |(p.coeff k : ℝ)| := by
    have h := Int.one_le_abs hck
    rw [← Int.cast_abs]; exact_mod_cast h
  have ht1 : t ≤ 1 := by
    have : (0:ℝ) ≤ H := Nat.cast_nonneg H
    by_cases hH0 : (H : ℝ) = 0
    · have hH' : H = 0 := by exact_mod_cast hH0
      have : l1 p = 0 := le_antisymm (by rw [hH'] at hH; exact_mod_cast hH) (l1_nonneg p)
      exfalso; apply hck
      have := coeff_le_l1 p k
      rw [‹l1 p = 0›] at this
      exact abs_nonpos_iff.1 this
    · have : (1:ℝ) ≤ H := by
        have : (0:ℝ) < H := lt_of_le_of_ne (Nat.cast_nonneg H) (Ne.symm hH0)
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => hH0 (by exact_mod_cast h))
      nlinarith
  have hl := ev_lead p k hk t ht0.le ht1
  have hl1 : (l1 p : ℝ) ≤ H := by exact_mod_cast hH
  have htk : 0 < t ^ k := pow_pos ht0 k
  have h2 : t ^ (k + 1) * (2 * (l1 p : ℝ)) ≤ t ^ k / 2 := by
    rw [pow_succ]
    have : t * (2 * (l1 p : ℝ)) ≤ 1 / 2 := by nlinarith
    nlinarith
  have h3 : t ^ k ≤ |(p.coeff k : ℝ) * t ^ k| := by
    rw [abs_mul, abs_of_pos htk]; nlinarith
  have := abs_sub_abs_le_abs_sub ((p.coeff k : ℝ) * t ^ k) (ev t p)
  rw [abs_sub_comm] at this
  linarith

theorem vertex_poly (Ap : R → ι → ℤ[X]) (bp : R → ℤ[X]) (K2 : ℕ) (hK : 1 ≤ K2)
    (hA : ∀ r c, l1 (Ap r c) ≤ K2) (hb : ∀ r, l1 (bp r) ≤ K2) (Q : ℕ) (hQ1 : 1 ≤ Q)
    (hQ : (Fintype.card ι + 1).factorial * K2 * (Fintype.card R * K2 ^ 2) ^ Fintype.card ι ≤ Q)
    (th : ℝ) (ht0 : 0 < th) (ht : 16 * (Q : ℝ) ^ 4 * th < 1)
    (hbdd : ∀ t, 0 < t → t ≤ th → ∀ x ∈ rowsSet Ap bp t, ∀ c, |x c| ≤ 1)
    (v : ι → ℝ) (hv : v ∈ Set.extremePoints ℝ (rowsSet Ap bp th)) :
    ∃ w : ι → ℚ, (∀ c, (w c).den ≤ Q) ∧ (∀ c, |(w c : ℝ) - v c| < 1 / (2 * (Q : ℝ) ^ 2)) ∧
      ∀ t, 0 < t → t ≤ th → ∃ y ∈ rowsSet Ap bp t, ∀ c, |y c - w c| ≤ 4 * (Q : ℝ) ^ 2 * t := by
  classical
  set d := Fintype.card ι with hd
  have hvm : v ∈ rowsSet Ap bp th := hv.1
  set B := Finset.univ.filter (fun r => ∑ c, ev th (Ap r c) * v c = ev th (bp r)) with hB
  have hker := ext_kernel (fun r c => ev th (Ap r c)) (fun r => ev th (bp r)) v hv
  obtain ⟨hdet, hcr⟩ := gram B (fun r c => ev th (Ap r c)) (fun r => ev th (bp r)) v
    (fun r hr => (Finset.mem_filter.1 hr).2)
    (fun w hw => hker w fun r hr => hw r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩))
  set Gp : Matrix ι ι ℤ[X] := fun c e => ∑ r ∈ B, Ap r c * Ap r e with hGp
  set hp : ι → ℤ[X] := fun c => ∑ r ∈ B, Ap r c * bp r with hhp
  set Δ := Gp.det with hΔ
  set N : ι → ℤ[X] := fun c => (Gp.updateCol c hp).det with hN
  let Gt : ℝ → Matrix ι ι ℝ := fun t c e => ∑ r ∈ B, ev t (Ap r c) * ev t (Ap r e)
  let ht' : ℝ → ι → ℝ := fun t c => ∑ r ∈ B, ev t (Ap r c) * ev t (bp r)
  have hmapG : ∀ t, (ev t).mapMatrix Gp = Gt t := by
    intro t; ext c e
    show ev t (∑ r ∈ B, Ap r c * Ap r e) = _
    rw [map_sum]; simp only [map_mul]; rfl
  have evΔ : ∀ t, ev t Δ = (Gt t).det := by
    intro t; rw [hΔ, RingHom.map_det, hmapG]
  have evN : ∀ t c, ev t (N c) = ((Gt t).updateCol c (ht' t)).det := by
    intro t c
    rw [hN, RingHom.map_det]
    congr 1
    rw [RingHom.mapMatrix_apply, Matrix.map_updateCol, ← RingHom.mapMatrix_apply, hmapG]
    congr 1
    funext c'; simp [hp, ht', map_sum, map_mul]
  have hΔth : ev th Δ ≠ 0 := by rw [evΔ]; exact hdet
  have hvN : ∀ c, v c = ev th (N c) / ev th Δ := by
    intro c; rw [evN, evΔ, ← hcr c]; exact (mul_div_cancel_left₀ (v c) hdet).symm

  set E : ℤ := (Fintype.card R : ℤ) * K2 ^ 2 with hE
  have hK2 : (0 : ℤ) ≤ K2 := Int.natCast_nonneg _
  have hprod : ∀ p q : ℤ[X], l1 p ≤ K2 → l1 q ≤ K2 → l1 (p * q) ≤ (K2 : ℤ) ^ 2 := by
    intro p q hp hq
    refine (l1_mul p q).trans ?_
    rw [sq]; exact mul_le_mul hp hq (l1_nonneg _) hK2
  have hsumB : ∀ f : R → ℤ[X], (∀ r, l1 (f r) ≤ (K2 : ℤ) ^ 2) → l1 (∑ r ∈ B, f r) ≤ E := by
    intro f hf
    refine (l1_sum _ _).trans ((Finset.sum_le_sum fun r _ => hf r).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hE]
    have : (B.card : ℤ) ≤ Fintype.card R := by exact_mod_cast Finset.card_le_univ B
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hGb : ∀ c e, l1 (Gp c e) ≤ E := fun c e => hsumB _ fun r => hprod _ _ (hA r c) (hA r e)
  have hhb : ∀ c, l1 (hp c) ≤ E := fun c => hsumB _ fun r => hprod _ _ (hA r c) (hb r)
  set H0 : ℤ := (d.factorial : ℤ) * E ^ d with hH0
  have hΔl : l1 Δ ≤ H0 := by
    have := l1_det Gp E hGb; exact this
  have hNl : ∀ c, l1 (N c) ≤ H0 := by
    intro c
    have := l1_det (Gp.updateCol c hp) E (fun i j => by
      rw [Matrix.updateCol_apply]; split_ifs
      · exact hhb i
      · exact hGb i j)
    exact_mod_cast this
  set Hb : ℕ := (d + 1).factorial * K2 * (Fintype.card R * K2 ^ 2) ^ d with hHb
  have hHbZ : (Hb : ℤ) = (d + 1) * K2 * H0 := by
    rw [hHb, hH0, hE, Nat.factorial_succ]; push_cast; ring
  have hH0nn : 0 ≤ H0 := le_trans (l1_nonneg _) hΔl
  have hH0Hb : H0 ≤ Hb := by
    rw [hHbZ]
    have : (1 : ℤ) ≤ (d + 1) * K2 := by
      have : (1:ℤ) ≤ K2 := by exact_mod_cast hK
      nlinarith
    nlinarith
  set g : R → ℤ[X] := fun r => bp r * Δ - ∑ c, Ap r c * N c with hg
  have hgl : ∀ r, l1 (g r) ≤ Hb := by
    intro r
    rw [hHbZ]
    refine (l1_sub _ _).trans ?_
    have h1 : l1 (bp r * Δ) ≤ K2 * H0 :=
      (l1_mul _ _).trans (mul_le_mul (hb r) hΔl (l1_nonneg _) hK2)
    have h2 : l1 (∑ c, Ap r c * N c) ≤ d * (K2 * H0) := by
      refine (l1_sum _ _).trans ?_
      refine (Finset.sum_le_sum fun c _ =>
        (l1_mul _ _).trans (mul_le_mul (hA r c) (hNl c) (l1_nonneg _) hK2)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  have hHbQ : (Hb : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hthQ : th * (2 * Q) ≤ 16 * (Q : ℝ) ^ 4 * th := by
    have : 2 * (Q:ℝ) ≤ 16 * Q ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hQ1r 3]
    nlinarith
  have htc : ∀ t, 0 < t → t ≤ th → t * ((Hb : ℝ) + 1) < 1 := by
    intro t h0 h1
    have : t * ((Hb : ℝ) + 1) ≤ th * (2 * Q) := by
      apply mul_le_mul h1 (by linarith) (by positivity) ht0.le
    linarith
  have ht4 : ∀ t, 0 < t → t ≤ th → 4 * t * (Hb : ℝ) ≤ 1 := by
    intro t h0 h1
    have : 4 * t * (Hb : ℝ) ≤ 4 * th * Q := by
      have := mul_le_mul h1 hHbQ (Nat.cast_nonneg _) ht0.le
      nlinarith
    have : 4 * th * (Q:ℝ) ≤ 16 * Q ^ 4 * th := by
      have : 4 * (Q:ℝ) ≤ 16 * Q ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hQ1r 3]
      nlinarith
    linarith
  have hΔ0 : Δ ≠ 0 := fun h => hΔth (by rw [h, map_zero])
  have hΔne : ∀ t, 0 < t → t ≤ th → ev t Δ ≠ 0 := by
    intro t h0 h1
    rw [ev_eq_map]
    exact intpoly_no_small_root Δ hΔ0 Hb (coeff_le_of_l1 Δ Hb (hΔl.trans hH0Hb)) t h0 (htc t h0 h1)
  have hsgn : ∀ p : ℤ[X], p ≠ 0 → l1 p ≤ Hb → ∀ t, 0 < t → t ≤ th →
      (0 < ev th p ↔ 0 < ev t p) := by
    intro p hp hl t h0 h1
    rw [ev_eq_map, ev_eq_map]
    exact intpoly_sign_const p hp Hb (coeff_le_of_l1 p Hb hl) th t ht0 (htc th ht0 le_rfl) h0
      (htc t h0 h1)
  have hnz : ∀ p : ℤ[X], p ≠ 0 → l1 p ≤ Hb → ∀ t, 0 < t → t ≤ th → ev t p ≠ 0 := by
    intro p hp hl t h0 h1
    rw [ev_eq_map]
    exact intpoly_no_small_root p hp Hb (coeff_le_of_l1 p Hb hl) t h0 (htc t h0 h1)
  set y : ℝ → ι → ℝ := fun t c => ev t (N c) / ev t Δ with hy
  have hkey : ∀ t r, ev t Δ ≠ 0 →
      ev t (bp r) - ∑ c, ev t (Ap r c) * y t c = ev t (g r) / ev t Δ := by
    intro t r hne
    simp only [hy, hg, map_sub, map_mul, map_sum]
    rw [eq_div_iff hne, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp
  have hyth : y th = v := by funext c; rw [hvN c]
  have hymem : ∀ t, 0 < t → t ≤ th → y t ∈ rowsSet Ap bp t := by
    intro t h0 h1 r
    have hne := hΔne t h0 h1
    have hk := hkey t r hne
    suffices 0 ≤ ev t (g r) / ev t Δ by linarith
    have hk0 := hkey th r hΔth
    rw [hyth] at hk0
    have hpos : 0 ≤ ev th (g r) / ev th Δ := by rw [← hk0]; linarith [hvm r]
    by_cases hg0 : g r = 0
    · rw [hg0, map_zero, zero_div]
    · exact sign_transfer _ _ _ _ (hnz _ hg0 (hgl r) th ht0 le_rfl) hΔth
        (hnz _ hg0 (hgl r) t h0 h1) hne (hsgn _ hg0 (hgl r) t h0 h1) (hsgn _ hΔ0 (hΔl.trans hH0Hb) t h0 h1)
        hpos
  have hybdd : ∀ t, 0 < t → t ≤ th → ∀ c, |y t c| ≤ 1 := fun t h0 h1 =>
    hbdd t h0 h1 _ (hymem t h0 h1)

  set k := Δ.natTrailingDegree with hk
  have hΔk : Δ.coeff k ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hΔ0
  have hΔlow : ∀ i < k, Δ.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hΔk1 : (1 : ℝ) ≤ |(Δ.coeff k : ℝ)| := by
    have h := Int.one_le_abs hΔk
    rw [← Int.cast_abs]; exact_mod_cast h
  have hth1 : th ≤ 1 := by
    have : th * (2 * Q) ≤ 1 := by linarith
    nlinarith
  have hNlow : ∀ c, ∀ i < k, (N c).coeff i = 0 := by
    intro c i hi
    by_contra hne
    have hN0 : N c ≠ 0 := fun h => hne (by rw [h, coeff_zero])
    set j0 := (N c).natTrailingDegree
    have hj0 : j0 ≤ i := natTrailingDegree_le_of_ne_zero hne
    have hlow := lead_lower (N c) hN0 Hb ((hNl c).trans hH0Hb) th ht0 (ht4 th ht0 le_rfl)
    have hup : |ev th Δ| ≤ th ^ k * l1 Δ := ev_tail Δ k hΔlow th ht0.le hth1
    have hvc := hybdd th ht0 le_rfl c
    rw [hyth, hvN c, abs_div] at hvc
    have hΔpos : 0 < |ev th Δ| := abs_pos.2 hΔth
    rw [div_le_one hΔpos] at hvc
    have hpow : th ^ k ≤ th ^ (j0 + 1) := pow_le_pow_of_le_one ht0.le hth1 (by omega)
    have hl1 : (l1 Δ : ℝ) ≤ Hb := by exact_mod_cast hΔl.trans hH0Hb
    have h4 := ht4 th ht0 le_rfl
    have : th ^ j0 / 2 ≤ th ^ (j0 + 1) * Hb := by
      calc th ^ j0 / 2 ≤ |ev th (N c)| := hlow
        _ ≤ |ev th Δ| := hvc
        _ ≤ th ^ k * l1 Δ := hup
        _ ≤ th ^ (j0 + 1) * Hb :=
          mul_le_mul hpow hl1 (by exact_mod_cast l1_nonneg Δ) (pow_nonneg ht0.le _)
    have hj : 0 < th ^ j0 := pow_pos ht0 _
    rw [pow_succ] at this
    nlinarith
  set w : ι → ℚ := fun c => ((N c).coeff k : ℚ) / (Δ.coeff k : ℚ) with hw
  have hwden : ∀ c, (w c).den ≤ Q := by
    intro c
    have h1 : ((w c).den : ℤ) ∣ Δ.coeff k := by
      rw [hw]; simp only; rw [← Rat.divInt_eq_div]; exact Rat.den_dvd _ _
    have h2 : ((w c).den : ℤ) ≤ |Δ.coeff k| := Int.le_of_dvd (abs_pos.2 hΔk) ((dvd_abs _ _).2 h1)
    have h3 : |Δ.coeff k| ≤ Hb := (coeff_le_l1 Δ k).trans (hΔl.trans hH0Hb)
    have : ((w c).den : ℤ) ≤ Q := h2.trans (h3.trans (by exact_mod_cast hQ))
    exact_mod_cast this
  have hest : ∀ t, 0 < t → t ≤ th → ∀ c, |y t c - w c| ≤ 4 * (Hb : ℝ) ^ 2 * t := by
    intro t h0 h1 c
    have ht1 : t ≤ 1 := h1.trans hth1
    set P : ℤ[X] := C (Δ.coeff k) * N c - C ((N c).coeff k) * Δ with hP
    have hPc : ∀ i < k + 1, P.coeff i = 0 := by
      intro i hi
      rw [hP, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [hNlow c i h, hΔlow i h]; ring
      · rw [h]; ring
    have hPl : l1 P ≤ 2 * (Hb : ℤ) ^ 2 := by
      refine (l1_sub _ _).trans ?_
      have hb1 : l1 (C (Δ.coeff k) * N c) ≤ (Hb : ℤ) * Hb := by
        refine (l1_mul _ _).trans ?_
        rw [l1_C]
        exact mul_le_mul ((coeff_le_l1 Δ k).trans (hΔl.trans hH0Hb)) ((hNl c).trans hH0Hb)
          (l1_nonneg _) (Int.natCast_nonneg _)
      have hb2 : l1 (C ((N c).coeff k) * Δ) ≤ (Hb : ℤ) * Hb := by
        refine (l1_mul _ _).trans ?_
        rw [l1_C]
        exact mul_le_mul ((coeff_le_l1 (N c) k).trans ((hNl c).trans hH0Hb)) (hΔl.trans hH0Hb)
          (l1_nonneg _) (Int.natCast_nonneg _)
      nlinarith
    have hPt := ev_tail P (k + 1) hPc t h0.le ht1
    have hPe : ev t P = (Δ.coeff k : ℝ) * ev t (N c) - ((N c).coeff k : ℝ) * ev t Δ := by
      rw [hP, map_sub, map_mul, map_mul, ev_C, ev_C]
    have hne := hΔne t h0 h1
    have hlow := lead_lower Δ hΔ0 Hb (hΔl.trans hH0Hb) t h0 (ht4 t h0 h1)
    have hdiff : y t c - w c = ev t P / (ev t Δ * Δ.coeff k) := by
      rw [hPe, hy, hw]
      simp only
      push_cast
      have : (Δ.coeff k : ℝ) ≠ 0 := by exact_mod_cast hΔk
      field_simp
    rw [hdiff, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have hPl' : (l1 P : ℝ) ≤ 2 * (Hb : ℝ) ^ 2 := by exact_mod_cast hPl
    have htk : 0 < t ^ k := pow_pos h0 k
    calc |ev t P| ≤ t ^ (k + 1) * l1 P := hPt
      _ ≤ t ^ (k + 1) * (2 * (Hb : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hPl' (by positivity)
      _ = 4 * (Hb : ℝ) ^ 2 * t * (t ^ k / 2 * 1) := by rw [pow_succ]; ring
      _ ≤ 4 * (Hb : ℝ) ^ 2 * t * (|ev t Δ| * |(Δ.coeff k : ℝ)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hlow hΔk1 (by norm_num) (abs_nonneg _)
  have hHbQ2 : (Hb : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHbQ 2
  refine ⟨w, hwden, fun c => ?_, fun t h0 h1 => ⟨y t, hymem t h0 h1, fun c => ?_⟩⟩
  · have := hest th ht0 le_rfl c
    rw [hyth, abs_sub_comm] at this
    have h2 : 4 * (Hb : ℝ) ^ 2 * th ≤ 4 * (Q : ℝ) ^ 2 * th := by nlinarith
    have h3 : 4 * (Q : ℝ) ^ 2 * th < 1 / (2 * (Q : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have := hest t h0 h1 c
    have h2 : 4 * (Hb : ℝ) ^ 2 * t ≤ 4 * (Q : ℝ) ^ 2 * t := by nlinarith
    linarith

end ProperEqExtensive.PPADRed.K2
end

section
open Classical

namespace ProperEqExtensive
namespace K2L

variable (T : TFDP)

theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega

theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)

theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)

theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih

theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this

def face (σ : Fin T.m) : Set (Fin T.m → ℝ) := {x | x ∈ T.seqPoly ∧ x σ = 1}

theorem l41a_ustar_eq (u : Fin T.m → ℝ) (σ : Fin T.m) :
    T.ustar u σ = sSup ((fun x => ip u x) '' face T σ) := rfl

theorem l41a_ip_le (u : Fin T.m → ℝ) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x ≤ ∑ k, |u k| := by
  unfold ip
  apply Finset.sum_le_sum
  intro k _
  have h0 := hx.2.2 k
  have h1 := l41a_le_one T hx k
  calc u k * x k ≤ |u k * x k| := le_abs_self _
    _ = |u k| * x k := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |u k| * 1 := by gcongr
    _ = |u k| := mul_one _

theorem l41a_bdd (u : Fin T.m → ℝ) (σ : Fin T.m) :
    BddAbove ((fun x => ip u x) '' face T σ) := by
  refine ⟨∑ k, |u k|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact l41a_ip_le T u hx.1

noncomputable def l41a_x (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  match h : T.dec τ with
  | none => 1
  | some j => if τ = a j then l41a_x a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_x_none (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m}
    (h : T.dec τ = none) : l41a_x T a w τ = 1 := by
  rw [l41a_x]; split <;> simp_all

theorem l41a_x_some (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : l41a_x T a w τ =
      if τ = a j then l41a_x T a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ := by
  rw [l41a_x]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

theorem l41a_x_root (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) : l41a_x T a w T.root = 1 :=
  l41a_x_none T a w ((T.dec_eq_none_iff _).2 rfl)

theorem l41a_x_flow (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (j : Fin T.k) : l41a_x T a w (T.parent j) = ∑ σ ∈ T.acts j, l41a_x T a w σ := by
  rw [← Finset.add_sum_erase _ _ (ha j)]
  rw [l41a_x_some T a w ((l41a_mem_acts T).1 (ha j)), if_pos rfl]
  have : ∀ b ∈ (T.acts j).erase (a j), l41a_x T a w b = w b := by
    intro b hb
    rw [l41a_x_some T a w ((l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb)),
      if_neg (Finset.ne_of_mem_erase hb)]
  rw [Finset.sum_congr rfl this]
  ring

theorem l41a_x_mem (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (hnn : ∀ τ, 0 ≤ l41a_x T a w τ) : l41a_x T a w ∈ T.seqPoly :=
  ⟨l41a_x_root T a w, l41a_x_flow T a ha w, hnn⟩

theorem l41a_pure_nonneg (c : Fin T.k → Fin T.m) (τ : Fin T.m) : 0 ≤ l41a_x T c 0 τ := by
  match h : T.dec τ with
  | none => rw [l41a_x_none T c 0 h]; norm_num
  | some j =>
    rw [l41a_x_some T c 0 h]
    split_ifs
    · simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact l41a_pure_nonneg c (T.parent j)
    · simp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def l41a_choice (σ : Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ b ∈ T.acts j, T.Anc b σ then h.choose else (T.actions_nonempty j).choose

theorem l41a_choice_mem (σ : Fin T.m) (j : Fin T.k) : l41a_choice T σ j ∈ T.acts j := by
  unfold l41a_choice
  split_ifs with h
  · exact h.choose_spec.1
  · exact (l41a_mem_acts T).2 (T.actions_nonempty j).choose_spec

theorem l41a_pure_path (σ τ : Fin T.m) (hτ : T.Anc τ σ) : l41a_x T (l41a_choice T σ) 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    have hex : ∃ b ∈ T.acts j, T.Anc b σ := ⟨τ, hτa, hτ⟩
    have hc : τ = l41a_choice T σ j := by
      unfold l41a_choice
      rw [dif_pos hex]
      exact l41a_act_unique T hτa hex.choose_spec.1 hτ hex.choose_spec.2
    rw [if_pos hc]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact l41a_pure_path σ (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_face_nonempty (σ : Fin T.m) : (face T σ).Nonempty :=
  ⟨l41a_x T (l41a_choice T σ) 0,
    l41a_x_mem T _ (l41a_choice_mem T σ) 0 (l41a_pure_nonneg T _),
    l41a_pure_path T σ σ Relation.ReflTransGen.refl⟩

theorem l41a_face_sub {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    face T b ⊆ face T (T.parent j) := by
  rintro x ⟨hx, hxb⟩
  refine ⟨hx, le_antisymm (l41a_le_one T hx _) ?_⟩
  rw [← hxb]
  exact l41a_le_parent T hx ((l41a_mem_acts T).1 hb)

theorem l41a_ustar_le_parent (u : Fin T.m → ℝ) {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    T.ustar u b ≤ T.ustar u (T.parent j) := by
  rw [l41a_ustar_eq, l41a_ustar_eq]
  exact csSup_le_csSup (l41a_bdd T u _) ((l41a_face_nonempty T b).image _)
    (Set.image_mono (l41a_face_sub T hb))

noncomputable def l41a_cond (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then x τ / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else x τ

noncomputable def l41a_fac (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then 1 / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else 1

theorem l41a_cond_eq (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) :
    l41a_cond T j a x τ = l41a_fac T j a x τ * x τ := by
  unfold l41a_cond l41a_fac
  split_ifs <;> ring

theorem l41a_cond_mem {j : Fin T.k} {a : Fin T.m} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (ha : a ∈ T.acts j) (hxa : 0 < x a) :
    l41a_cond T j a x ∈ face T a := by
  have hnotS : ∀ τ, T.dec τ = none → ¬ ∃ b ∈ T.acts j, T.Anc b τ := by
    rintro τ hτ ⟨b, hb, hbτ⟩
    have h1 := l41a_anc_root' T ((T.dec_eq_none_iff τ).1 hτ ▸ hbτ)
    have h2 := (l41a_mem_acts T).1 hb
    rw [h1, (T.dec_eq_none_iff _).2 rfl] at h2
    cases h2
  have hnotA : ¬ T.Anc a T.root := by
    intro h
    have := l41a_anc_root' T h
    rw [this] at ha
    have := (l41a_mem_acts T).1 ha
    rw [(T.dec_eq_none_iff _).2 rfl] at this
    cases this
  have hrefl : T.Anc a a := Relation.ReflTransGen.refl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold l41a_cond
    rw [if_neg hnotA, if_neg (hnotS _ ((T.dec_eq_none_iff _).2 rfl))]
    exact hx.1
  · intro j'
    by_cases hj : j' = j
    · subst hj
      have hpA : ¬ T.Anc a (T.parent j') := l41a_not_anc_parent T ha
      have hpS : ¬ ∃ b ∈ T.acts j', T.Anc b (T.parent j') := by
        rintro ⟨b, hb, h⟩; exact l41a_not_anc_parent T hb h
      have lhs : l41a_cond T j' a x (T.parent j') = 1 := by
        unfold l41a_cond; rw [if_neg hpA, if_neg hpS, hp]
      rw [lhs, Finset.sum_eq_single a]
      · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']
      · intro b hb hba
        unfold l41a_cond
        have : ¬ T.Anc a b := by
          intro h
          rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
          · exact hba h.symm
          · exact hpA h
        rw [if_neg this, if_pos ⟨b, hb, Relation.ReflTransGen.refl⟩]
      · intro h; exact absurd ha h
    · have hfac : ∀ σ ∈ T.acts j', l41a_fac T j a x σ = l41a_fac T j a x (T.parent j') := by
        intro σ hσ
        have hd := (l41a_mem_acts T).1 hσ
        have e1 : T.Anc a σ ↔ T.Anc a (T.parent j') := by
          rw [l41a_anc_child T hd]
          constructor
          · rintro (h | h)
            · subst h
              have := (l41a_mem_acts T).1 ha
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact h
          · exact Or.inr
        have e2 : (∃ b ∈ T.acts j, T.Anc b σ) ↔ ∃ b ∈ T.acts j, T.Anc b (T.parent j') := by
          constructor
          · rintro ⟨b, hb, h⟩
            rcases (l41a_anc_child T hd).1 h with h | h
            · subst h
              have := (l41a_mem_acts T).1 hb
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact ⟨b, hb, h⟩
          · rintro ⟨b, hb, h⟩
            exact ⟨b, hb, (l41a_anc_child T hd).2 (Or.inr h)⟩
        unfold l41a_fac
        simp only [e1, e2]
      rw [l41a_cond_eq, Finset.sum_congr rfl (fun σ hσ => by rw [l41a_cond_eq, hfac σ hσ]),
        ← Finset.mul_sum, ← hx.2.1 j']
  · intro τ
    rw [l41a_cond_eq]
    have h0 := hx.2.2 τ
    unfold l41a_fac
    split_ifs
    · exact mul_nonneg (by positivity) h0
    · simp
    · simpa using h0
  · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']

theorem l41a_decomp {j : Fin T.k} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (τ : Fin T.m) :
    x τ = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ := by
  by_cases hS : ∃ b ∈ T.acts j, T.Anc b τ
  · obtain ⟨b, hb, hbτ⟩ := hS
    have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a),
        x a * l41a_cond T j a x τ = if b = a then x τ else 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      by_cases hab : b = a
      · subst hab
        rw [if_pos hbτ, if_pos rfl]
        have := ha.2.ne'
        field_simp
      · have : ¬ T.Anc a τ := fun h => hab (l41a_act_unique T hb ha.1 hbτ h)
        rw [if_neg this, if_pos ⟨b, hb, hbτ⟩, if_neg hab, mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_filter, not_and] at h
      have h1 : x b = 0 := le_antisymm (not_lt.1 (h hb)) (hx.2.2 b)
      exact le_antisymm (h1 ▸ l41a_le_anc T hx hbτ) (hx.2.2 τ)
  · have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ = x a * x τ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      rw [if_neg (fun h => hS ⟨a, ha.1, h⟩), if_neg hS]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
      rw [Finset.sum_filter, ← hp, hx.2.1 j]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.1 h) (hx.2.2 a)).symm
    rw [hsum, one_mul]

theorem l41a_ip_le_max (u : Fin T.m → ℝ) (j : Fin T.k) {x : Fin T.m → ℝ} (hx : x ∈ face T (T.parent j)) :
    ip u x ≤ (T.acts j).sup' (let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩)
      (T.ustar u) := by
  set M := (T.acts j).sup' _ (T.ustar u)
  have hdec : ip u x = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x) := by
    unfold ip
    rw [Finset.sum_congr rfl (fun τ _ => by rw [l41a_decomp T hx.1 hx.2 τ])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun τ _ => by ring))
  rw [hdec]
  have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
    rw [Finset.sum_filter, ← hx.2, hx.1.2.1 j]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (hx.1.2.2 a)).symm
  calc ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x)
      ≤ ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * M := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.mem_filter] at ha
        apply mul_le_mul_of_nonneg_left _ ha.2.le
        calc ip u (l41a_cond T j a x) ≤ T.ustar u a := by
              rw [l41a_ustar_eq]
              exact le_csSup (l41a_bdd T u a) ⟨_, l41a_cond_mem T hx.1 hx.2 ha.1 ha.2, rfl⟩
          _ ≤ M := Finset.le_sup' _ ha.1
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem l41a_ustar_best (u : Fin T.m → ℝ) (j : Fin T.k) :
    ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) := by
  have hne : (T.acts j).Nonempty :=
    let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩
  obtain ⟨a, ha, hM⟩ := Finset.exists_mem_eq_sup' hne (T.ustar u)
  refine ⟨a, ha, le_antisymm (l41a_ustar_le_parent T u ha) ?_⟩
  rw [l41a_ustar_eq T u (T.parent j)]
  apply csSup_le ((l41a_face_nonempty T _).image _)
  rintro _ ⟨x, hx, rfl⟩
  have := l41a_ip_le_max T u j hx
  rw [← hM]
  convert this using 2

end K2L
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L

variable (T : TFDP)

noncomputable def alg_dl (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (τ : Fin T.m) : ℝ :=
  match T.dec τ with
  | none => 0
  | some j => W (b j) - W τ

theorem alg_dl_none (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m}
    (h : T.dec τ = none) : alg_dl T W b τ = 0 := by
  unfold alg_dl; rw [h]

theorem alg_dl_some (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : alg_dl T W b τ = W (b j) - W τ := by
  unfold alg_dl; rw [h]

theorem alg_sum_dec (g : Fin T.k → Fin T.m → ℝ) :
    ∑ a, (match T.dec a with | none => 0 | some j => g j a) = ∑ j, ∑ a ∈ T.acts j, g j a := by
  rw [← Finset.sum_fiberwise Finset.univ T.dec, Fintype.sum_option]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a => T.dec a = none),
      (match T.dec a with | none => 0 | some j => g j a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : Finset.univ.filter (fun a => T.dec a = some j) = T.acts j := by
    ext a; simp [TFDP.acts]
  rw [hs]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [(l41a_mem_acts T).1 ha]

theorem alg_ip_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x = W T.root - ∑ τ, x τ * alg_dl T W b τ := by
  have hsplit : ip u x = ∑ a, W a * x a - ∑ j, W (b j) * x (T.parent j) := by
    unfold ip
    have e : ∀ τ, u τ * x τ = W τ * x τ -
        (∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j)) * x τ := by
      intro τ
      have := hbell τ
      rw [show u τ = W τ - ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) by linarith]
      ring
    rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ T.parent (fun j => W (b j) * x (T.parent j))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]
  have hflow : ∑ j, W (b j) * x (T.parent j) =
      ∑ a, (match T.dec a with | none => 0 | some j => W (b j) * x a) := by
    rw [alg_sum_dec T (fun j a => W (b j) * x a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx.2.1 j, Finset.mul_sum]
  rw [hsplit, hflow, ← Finset.sum_sub_distrib]
  have hpt : ∀ a, W a * x a - (match T.dec a with | none => 0 | some j => W (b j) * x a) =
      (if a = T.root then W T.root else 0) - x a * alg_dl T W b a := by
    intro a
    match h : T.dec a with
    | none =>
      have ha := (T.dec_eq_none_iff a).1 h
      subst ha
      rw [alg_dl_none T W b h, if_pos rfl, hx.1]; ring
    | some j =>
      have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at h; cases h
      rw [alg_dl_some T W b h, if_neg ha]; ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem alg_dl_nonneg (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j)) (τ : Fin T.m) : 0 ≤ alg_dl T W b τ := by
  match h : T.dec τ with
  | none => rw [alg_dl_none T W b h]
  | some j =>
    rw [alg_dl_some T W b h]
    have := hmax j τ ((l41a_mem_acts T).2 h)
    linarith

theorem alg_pure_path (σ : Fin T.m) (c : Fin T.k → Fin T.m)
    (hc : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a) (τ : Fin T.m) (hτ : T.Anc τ σ) :
    l41a_x T c 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    rw [if_pos (hc j τ hτa hτ).symm]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact alg_pure_path σ c hc (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def alg_c (σ : Fin T.m) (b : Fin T.k → Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else b j

theorem alg_ustar_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j))
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) :
    T.ustar u σ = W T.root - ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
  have hdl := alg_dl_nonneg T W b hmax
  apply le_antisymm
  · rw [l41a_ustar_eq]
    apply csSup_le ((l41a_face_nonempty T σ).image _)
    rintro _ ⟨x, hx, rfl⟩
    show ip u x ≤ _
    rw [alg_ip_eq T u W b hbell hx.1]
    have h1 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ := by
      refine Finset.sum_congr rfl (fun τ hτ => ?_)
      have hA := (Finset.mem_filter.1 hτ).2
      have : x τ = 1 := le_antisymm (l41a_le_one T hx.1 τ) (hx.2 ▸ l41a_le_anc T hx.1 hA)
      rw [this, one_mul]
    have h2 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ ≤
        ∑ τ, x τ * alg_dl T W b τ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ => mul_nonneg (hx.1.2.2 τ) (hdl τ))
    linarith
  · have hcs : ∀ j a, a ∈ T.acts j → T.Anc a σ → alg_c T σ b j = a := by
      intro j a ha hA
      have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
      unfold alg_c
      rw [dif_pos hex]
      exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
    have hcm : ∀ j, alg_c T σ b j ∈ T.acts j := by
      intro j
      unfold alg_c
      split_ifs with h
      · exact h.choose_spec.1
      · exact hb j
    set z := l41a_x T (alg_c T σ b) 0 with hz
    have hzmem : z ∈ T.seqPoly := l41a_x_mem T _ hcm 0 (l41a_pure_nonneg T _)
    have hzσ : z σ = 1 := alg_pure_path T σ _ hcs σ Relation.ReflTransGen.refl
    have hle : ip u z ≤ T.ustar u σ := by
      rw [l41a_ustar_eq]
      exact le_csSup (l41a_bdd T u σ) ⟨z, ⟨hzmem, hzσ⟩, rfl⟩
    rw [alg_ip_eq T u W b hbell hzmem] at hle
    have hsum : ∑ τ, z τ * alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs with hA
      · rw [hz, alg_pure_path T σ _ hcs τ hA, one_mul]
      · match h : T.dec τ with
        | none => rw [alg_dl_none T W b h, mul_zero]
        | some j =>
          rw [hz, l41a_x_some T _ 0 h]
          split_ifs with hτ
          · have : alg_dl T W b τ = 0 := by
              rw [alg_dl_some T W b h]
              have hc : alg_c T σ b j = b j := by
                unfold alg_c
                rw [dif_neg]
                rintro ⟨a, ha, hAa⟩
                have := hcs j a ha hAa
                exact hA (by rw [hτ, this]; exact hAa)
              rw [hτ, hc]; ring
            rw [this, mul_zero]
          · simp
    linarith

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

theorem alg_getD_map_range {β : Type} (m : ℕ) (f : ℕ → β) (d : β) (τ : ℕ) :
    ((List.range m).map f).getD τ d = if τ < m then f τ else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem alg_sum_filter_range {R : Type} [AddCommMonoid R] (m : ℕ) (p : ℕ → Bool) (f : ℕ → R) :
    (((List.range m).filter p).map f).sum = ∑ i : Fin m, if p i then f i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    by_cases hp : p m <;> simp [hp]

theorem alg_len_filter_range (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = (Finset.univ.filter (fun i : Fin m => p i = true)).card := by
  have h := alg_sum_filter_range (R := ℕ) m p (fun _ => 1)
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h
  rw [h, Finset.card_filter]

theorem alg_find_congr (l : List ℕ) (p q : ℕ → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    simp only [List.find?_cons, ha]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem alg_any_congr {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem alg_bestOf_spec (us : List ℚ) (S : List (List Bool)) (as : List ℕ) (h : as ≠ []) :
    bestOf us S as ∈ as ∧
      ∀ b ∈ as, valS us (S.getD b []) ≤ valS us (S.getD (bestOf us S as) []) := by
  obtain ⟨a, ha, hmax⟩ := as.toFinset.exists_max_image (fun b => valS us (S.getD b []))
    (by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil as h; exact ⟨x, by simpa using hx⟩)
  rw [List.mem_toFinset] at ha
  unfold bestOf
  cases hf : as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤
      valS us (S.getD a [])))) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf a ha
    apply this
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro b hb
    exact hmax b (by simpa using hb)
  | some c =>
    have hc := List.find?_some hf
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    exact ⟨List.mem_of_find?_eq_some hf, hc⟩

theorem alg_bestOf_congr (us : List ℚ) (S S' : List (List Bool)) (as : List ℕ)
    (h : ∀ a ∈ as, S.getD a [] = S'.getD a []) : bestOf us S as = bestOf us S' as := by
  unfold bestOf
  rw [alg_find_congr as _ _ (fun x hx => ?_)]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro H b hb; rw [← h b hb, ← h x hx]; exact H b hb
  · intro H b hb; rw [h b hb, h x hx]; exact H b hb

theorem alg_decN_zero {k : ℕ} (o : Option (Fin k)) : decN o = 0 ↔ o = none := by
  cases o <;> simp [decN]

theorem alg_decN_succ {k : ℕ} (o : Option (Fin k)) (j : Fin k) :
    decN o = j.val + 1 ↔ o = some j := by
  cases o with
  | none => simp [decN]
  | some i => simp [decN, Fin.ext_iff]

section
variable (T : TFDP) (u : Fin T.m → ℚ)

theorem alg_M : M (dataOf T u) = T.m := by simp [M, dataOf]
theorem alg_K : K (dataOf T u) = T.k := by simp [K, dataOf]
theorem alg_len_us : (dataOf T u).2.2.2.length = T.m := by simp [dataOf]

theorem alg_decOf (σ : ℕ) (h : σ < T.m) : decOf (dataOf T u) σ = decN (T.dec ⟨σ, h⟩) := by
  simp [decOf, dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_parOf (j : ℕ) (h : j < T.k) : parOf (dataOf T u) j = T.parent ⟨j, h⟩ := by
  simp [parOf, dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_us (i : ℕ) (h : i < T.m) : (dataOf T u).2.2.2.getD i 0 = u ⟨i, h⟩ := by
  simp [dataOf, List.getD_eq_getElem?_getD, h]

theorem alg_mem_acts (j : Fin T.k) (a : ℕ) :
    a ∈ (actsL (dataOf T u)).getD j [] ↔ ∃ h : a < T.m, T.dec ⟨a, h⟩ = some j := by
  rw [actsL, alg_getD_map_range, if_pos (by rw [alg_K]; exact j.2)]
  simp only [List.mem_filter, List.mem_range, alg_M, beq_iff_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, (alg_decN_succ _ j).1 (by rw [← alg_decOf T u a h]; exact e)⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [alg_decOf T u a h]; exact (alg_decN_succ _ j).2 e⟩

theorem alg_acts_ne (j : Fin T.k) : (actsL (dataOf T u)).getD j [] ≠ [] := by
  obtain ⟨σ, hσ⟩ := T.actions_nonempty j
  intro h
  have := (alg_mem_acts T u j σ).2 ⟨σ.2, by simpa using hσ⟩
  rw [h] at this
  simp at this

theorem alg_mem_kids (τ : Fin T.m) (j : ℕ) :
    j ∈ (kidsJ (dataOf T u)).getD τ [] ↔ ∃ h : j < T.k, T.parent ⟨j, h⟩ = τ := by
  rw [kidsJ, alg_getD_map_range, if_pos (by rw [alg_M]; exact τ.2)]
  simp only [List.mem_filter, List.mem_range, alg_K, beq_iff_eq]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, Fin.ext (by rw [← alg_parOf T u j h]; exact e)⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by rw [alg_parOf T u j h, e]⟩

theorem alg_valS (s : List Bool) :
    valS (dataOf T u).2.2.2 s = ∑ i : Fin T.m, if s.getD i false then u i else 0 := by
  unfold valS
  rw [alg_sum_filter_range]
  have e1 : ∀ i : Fin T.m, (if s.getD i false then u i else 0) =
      (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0) i := by
    intro i
    simp only
    split_ifs
    · rw [alg_us T u i i.2]
    · rfl
  rw [Finset.sum_congr rfl (fun i _ => e1 i)]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => if s.getD n false then (dataOf T u).2.2.2.getD n 0 else 0),
    alg_len_us]

end

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

def Wv (d : Data) (τ : ℕ) : ℚ := valS d.2.2.2 ((Sf d).getD τ [])

section
variable (T : TFDP) (u : Fin T.m → ℚ)

def alg_S (n : ℕ) : List (List Bool) :=
  (Sstep ((dataOf T u).2.2.2, actsL (dataOf T u), kidsJ (dataOf T u)))^[n] []

def alg_bN (n j : ℕ) : ℕ :=
  bestOf (dataOf T u).2.2.2 (alg_S T u n) ((actsL (dataOf T u)).getD j [])

theorem alg_bN_spec (n : ℕ) (j : Fin T.k) :
    ∃ h : alg_bN T u n j < T.m, T.dec ⟨alg_bN T u n j, h⟩ = some j :=
  (alg_mem_acts T u j _).1 (alg_bestOf_spec _ _ _ (alg_acts_ne T u j)).1

def alg_bF (n : ℕ) (j : Fin T.k) : Fin T.m := ⟨alg_bN T u n j, (alg_bN_spec T u n j).1⟩

theorem alg_bF_dec (n : ℕ) (j : Fin T.k) : T.dec (alg_bF T u n j) = some j :=
  (alg_bN_spec T u n j).2

theorem alg_bF_max (n : ℕ) (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    valS (dataOf T u).2.2.2 ((alg_S T u n).getD a []) ≤
      valS (dataOf T u).2.2.2 ((alg_S T u n).getD (alg_bF T u n j) []) :=
  (alg_bestOf_spec _ _ _ (alg_acts_ne T u j)).2 a ((alg_mem_acts T u j a).2 ⟨a.2, ha⟩)

theorem alg_Sstep_getD (S : List (List Bool)) (τ : Fin T.m) :
    (Sstep ((dataOf T u).2.2.2, actsL (dataOf T u), kidsJ (dataOf T u)) S).getD τ [] =
      (List.range T.m).map (fun i => i == (τ : ℕ) ||
        ((kidsJ (dataOf T u)).getD τ []).any (fun j =>
          (S.getD (bestOf (dataOf T u).2.2.2 S ((actsL (dataOf T u)).getD j [])) []).getD i
            false)) := by
  unfold Sstep
  simp only
  rw [alg_len_us, alg_getD_map_range, if_pos τ.2]

theorem alg_S_succ_getD (n : ℕ) (τ : Fin T.m) :
    (alg_S T u (n + 1)).getD τ [] =
      (List.range T.m).map (fun i => i == (τ : ℕ) ||
        ((kidsJ (dataOf T u)).getD τ []).any (fun j =>
          ((alg_S T u n).getD (alg_bN T u n j) []).getD i false)) := by
  rw [alg_S, Function.iterate_succ_apply', ← alg_S, alg_Sstep_getD]
  rfl

theorem alg_S_bit (n : ℕ) (τ : Fin T.m) (i : ℕ) :
    ((alg_S T u (n + 1)).getD τ []).getD i false = true ↔
      ∃ hi : i < T.m, ((⟨i, hi⟩ : Fin T.m) = τ ∨ ∃ j : Fin T.k, T.parent j = τ ∧
        ((alg_S T u n).getD (alg_bF T u n j) []).getD i false = true) := by
  rw [alg_S_succ_getD, alg_getD_map_range]
  by_cases hi : i < T.m
  · rw [if_pos hi]
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨hi, Or.inl (Fin.ext h)⟩
      · obtain ⟨hjk, hp⟩ := (alg_mem_kids T u τ j).1 hj
        exact ⟨hi, Or.inr ⟨⟨j, hjk⟩, hp, h⟩⟩
    · rintro ⟨_, h | ⟨j, hj, h⟩⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr ⟨j, (alg_mem_kids T u τ j).2 ⟨j.2, hj⟩, h⟩
  · rw [if_neg hi]
    simp [hi]

theorem alg_S_anc (n : ℕ) (τ : Fin T.m) (i : ℕ)
    (h : ((alg_S T u n).getD τ []).getD i false = true) : ∃ hi : i < T.m, T.Anc τ ⟨i, hi⟩ := by
  induction n generalizing τ i with
  | zero => simp [alg_S] at h
  | succ n ih =>
    obtain ⟨hi, h | ⟨j, hj, h⟩⟩ := (alg_S_bit T u n τ i).1 h
    · exact ⟨hi, by rw [h]; exact Relation.ReflTransGen.refl⟩
    · obtain ⟨hi', hA⟩ := ih _ i h
      refine ⟨hi', Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, alg_bF_dec T u n j, hj⟩) hA⟩

theorem alg_S_val (n : ℕ) (τ : Fin T.m) :
    valS (dataOf T u).2.2.2 ((alg_S T u (n + 1)).getD τ []) = u τ +
      ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
        valS (dataOf T u).2.2.2 ((alg_S T u n).getD (alg_bF T u n j) []) := by
  simp only [alg_valS]
  simp_rw [← Finset.sum_filter]
  set F : Fin T.k → Finset (Fin T.m) := fun j => Finset.univ.filter
    (fun i : Fin T.m => ((alg_S T u n).getD (alg_bF T u n j) []).getD i false = true) with hF
  have hset : Finset.univ.filter (fun i : Fin T.m => ((alg_S T u (n + 1)).getD τ []).getD i false = true) =
      insert τ ((Finset.univ.filter (fun j => T.parent j = τ)).biUnion F) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
      hF]
    rw [alg_S_bit]
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl (by rw [← h])
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨i.2, Or.inl (by rw [h])⟩
      · exact ⟨i.2, Or.inr h⟩
  have hnot : τ ∉ (Finset.univ.filter (fun j => T.parent j = τ)).biUnion F := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hF]
    rintro ⟨j, hj, h⟩
    obtain ⟨_, hA⟩ := alg_S_anc T u n _ _ h
    apply l41a_not_anc_parent T ((l41a_mem_acts T).2 (alg_bF_dec T u n j))
    rw [hj]; exact hA
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun j => T.parent j = τ))) F := by
    intro j hj j' hj' hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    rw [Function.onFun, Finset.disjoint_left]
    intro i h1 h2
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, hA1⟩ := alg_S_anc T u n _ _ h1
    obtain ⟨_, hA2⟩ := alg_S_anc T u n _ _ h2
    have key : ∀ a b : Fin T.k, T.parent a = τ → T.parent b = τ → a ≠ b →
        ¬ T.Anc (alg_bF T u n a) (alg_bF T u n b) := by
      intro a b ha hb hab hA
      rcases (l41a_anc_child T (alg_bF_dec T u n b)).1 hA with e | e
      · apply hab
        have := alg_bF_dec T u n a
        rw [e, alg_bF_dec T u n b] at this
        exact (Option.some_inj.1 this).symm
      · rw [hb, ← ha] at e
        exact l41a_not_anc_parent T ((l41a_mem_acts T).2 (alg_bF_dec T u n a)) e
    rcases l41a_anc_total T hA1 hA2 with e | e
    · exact key j j' hj hj' hne e
    · exact key j' j hj' hj (Ne.symm hne) e
  rw [hset, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]

noncomputable def alg_h (τ : Fin T.m) : ℕ := (Finset.univ.filter (fun i => T.Anc i τ ∧ i ≠ τ)).card

theorem alg_h_lt (τ : Fin T.m) : alg_h T τ < T.m := by
  unfold alg_h
  calc _ < (Finset.univ : Finset (Fin T.m)).card :=
        Finset.card_lt_card ((Finset.filter_ssubset).2 ⟨τ, Finset.mem_univ _, by simp⟩)
    _ = T.m := by simp

theorem alg_h_child {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    alg_h T σ = alg_h T (T.parent j) + 1 := by
  have hσ : σ ∈ T.acts j := (l41a_mem_acts T).2 h
  have e1 : Finset.univ.filter (fun i => T.Anc i σ ∧ i ≠ σ) =
      Finset.univ.filter (fun i => T.Anc i (T.parent j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [l41a_anc_child T h]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1
      refine ⟨Or.inr h1, ?_⟩
      rintro rfl
      exact l41a_not_anc_parent T hσ h1
  have e2 : Finset.univ.filter (fun i => T.Anc i (T.parent j)) =
      insert (T.parent j) (Finset.univ.filter (fun i => T.Anc i (T.parent j) ∧ i ≠ T.parent j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h1
      by_cases e : i = T.parent j
      · exact Or.inl e
      · exact Or.inr ⟨h1, e⟩
    · rintro (e | ⟨h1, _⟩)
      · rw [e]; exact Relation.ReflTransGen.refl
      · exact h1
  unfold alg_h
  rw [e1, e2, Finset.card_insert_of_notMem (by simp)]

theorem alg_h_root : alg_h T T.root = 0 := by
  unfold alg_h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨h1, h2⟩
  exact h2 (l41a_anc_root' T h1)

theorem alg_S_stab (n : ℕ) (τ : Fin T.m) (h : T.m ≤ alg_h T τ + n) :
    (alg_S T u (n + 1)).getD τ [] = (alg_S T u n).getD τ [] := by
  induction n generalizing τ with
  | zero => have := alg_h_lt T τ; omega
  | succ n ih =>
    have hag : ∀ j : Fin T.k, T.parent j = τ → ∀ a : Fin T.m, T.dec a = some j →
        (alg_S T u (n + 1)).getD a [] = (alg_S T u n).getD a [] := by
      intro j hj a ha
      apply ih
      rw [alg_h_child T ha, hj]; omega
    rw [alg_S_succ_getD, alg_S_succ_getD]
    congr 1
    funext i
    congr 1
    apply alg_any_congr
    intro j hj
    obtain ⟨hjk, hp⟩ := (alg_mem_kids T u τ j).1 hj
    have hb : alg_bN T u (n + 1) j = alg_bN T u n j := by
      unfold alg_bN
      apply alg_bestOf_congr
      intro a ha
      obtain ⟨ha', hd⟩ := (alg_mem_acts T u ⟨j, hjk⟩ a).1 ha
      exact hag ⟨j, hjk⟩ hp ⟨a, ha'⟩ hd
    rw [hb]
    have := hag ⟨j, hjk⟩ hp (alg_bF T u n ⟨j, hjk⟩) (alg_bF_dec T u n _)
    exact congrArg (fun l => l.getD i false) this

theorem alg_Sf : Sf (dataOf T u) = alg_S T u T.m := by
  unfold Sf alg_S; rw [alg_M]

theorem alg_bestF (j : Fin T.k) : bestF (dataOf T u) j = alg_bF T u T.m j := by
  unfold bestF; rw [alg_Sf]; rfl

theorem alg_bell (τ : Fin T.m) :
    Wv (dataOf T u) τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
      Wv (dataOf T u) (alg_bF T u T.m j) := by
  unfold Wv
  rw [alg_Sf, ← alg_S_stab T u T.m τ (by omega), alg_S_val]

theorem alg_Wmax (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    Wv (dataOf T u) a ≤ Wv (dataOf T u) (alg_bF T u T.m j) := by
  unfold Wv; rw [alg_Sf]; exact alg_bF_max T u T.m j a ha

end

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

variable (T : TFDP)

theorem k2_pureOf_eq (c : Fin T.k → Fin T.m) (τ : Fin T.m) :
    ((pureOf T c τ : ℚ) : ℝ) = l41a_x T c 0 τ := by
  induction hd : T.depth τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
  match h : T.dec τ with
  | none =>
    rw [l41a_x_none T c 0 h]
    have hr := (T.dec_eq_none_iff τ).1 h
    unfold pureOf
    rw [if_pos]; · simp
    intro τ' hτ' j hj
    rw [hr] at hτ'
    have := l41a_anc_root' T hτ'
    rw [this, (T.dec_eq_none_iff _).2 rfl] at hj
    cases hj
  | some j =>
    rw [l41a_x_some T c 0 h]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hlt : T.depth (T.parent j) < n := hd ▸ T.depth_lt τ j h
    have ihp := ih _ hlt (T.parent j) rfl
    unfold pureOf at ihp ⊢
    by_cases hc : τ = c j
    · rw [if_pos hc, ← ihp]
      congr 1
      apply if_congr _ rfl rfl
      constructor
      · intro H τ' hτ' j' hj'
        exact H τ' ((l41a_anc_child T h).2 (Or.inr hτ')) j' hj'
      · intro H τ' hτ' j' hj'
        rcases (l41a_anc_child T h).1 hτ' with e | e
        · subst e; rw [h] at hj'; cases hj'; exact hc
        · exact H τ' e j' hj'
    · rw [if_neg hc, if_neg]
      · simp
      · intro H
        exact hc (H τ Relation.ReflTransGen.refl j h)

theorem k2_frz_eq (b : Fin T.k → Fin T.m) (σ : Fin T.m) :
    (fun τ => ((frz T b σ τ : ℚ) : ℝ)) = l41a_x T (alg_c T σ b) 0 := by
  funext τ
  exact k2_pureOf_eq T _ τ

theorem k2_alg_c_mem (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j) (σ : Fin T.m) (j : Fin T.k) :
    alg_c T σ b j ∈ T.acts j := by
  unfold alg_c
  split_ifs with h
  · exact h.choose_spec.1
  · exact hb j

theorem k2_alg_c_path (b : Fin T.k → Fin T.m) (σ : Fin T.m) :
    ∀ j a, a ∈ T.acts j → T.Anc a σ → alg_c T σ b j = a := by
  intro j a ha hA
  have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
  unfold alg_c
  rw [dif_pos hex]
  exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA

theorem k2_frz_mem (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j) (σ : Fin T.m) :
    l41a_x T (alg_c T σ b) 0 ∈ T.seqPoly :=
  l41a_x_mem T _ (k2_alg_c_mem T b hb σ) 0 (l41a_pure_nonneg T _)

theorem k2_frz_one (b : Fin T.k → Fin T.m) (σ : Fin T.m) :
    l41a_x T (alg_c T σ b) 0 σ = 1 :=
  alg_pure_path T σ _ (k2_alg_c_path T b σ) σ Relation.ReflTransGen.refl

theorem k2_ip_frz (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) :
    ip u (l41a_x T (alg_c T σ b) 0) =
      W T.root - ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
  have hcs := k2_alg_c_path T b σ
  set z := l41a_x T (alg_c T σ b) 0 with hz
  have hzmem : z ∈ T.seqPoly := k2_frz_mem T b hb σ
  rw [alg_ip_eq T u W b hbell hzmem]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  split_ifs with hA
  · rw [hz, alg_pure_path T σ _ hcs τ hA, one_mul]
  · match h : T.dec τ with
    | none => rw [alg_dl_none T W b h, mul_zero]
    | some j =>
      rw [hz, l41a_x_some T _ 0 h]
      split_ifs with hτ
      · have : alg_dl T W b τ = 0 := by
          rw [alg_dl_some T W b h]
          have hc : alg_c T σ b j = b j := by
            unfold alg_c
            rw [dif_neg]
            rintro ⟨a, ha, hAa⟩
            have := hcs j a ha hAa
            exact hA (by rw [hτ, this]; exact hAa)
          rw [hτ, hc]; ring
        rw [this, mul_zero]
      · simp

theorem k2_ustar_frz (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j))
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) : T.ustar u σ = ip u (l41a_x T (alg_c T σ b) 0) := by
  rw [alg_ustar_eq T u W b hb hmax hbell σ, k2_ip_frz T u W b hb hbell σ]

theorem k2_filter_child {a : Fin T.m} {j : Fin T.k} (h : T.dec a = some j) :
    Finset.univ.filter (fun τ => T.Anc τ a) =
      insert a (Finset.univ.filter (fun τ => T.Anc τ (T.parent j))) := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact l41a_anc_child T h

theorem k2_not_anc_parent {a : Fin T.m} {j : Fin T.k} (h : T.dec a = some j) :
    a ∉ Finset.univ.filter (fun τ => T.Anc τ (T.parent j)) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hA
  have h1 := l41a_anc_depth_le T hA
  have h2 := T.depth_lt a j h
  omega

theorem k2_bell_diff (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    {a : Fin T.m} {j : Fin T.k} (ha : T.dec a = some j) :
    ip u (l41a_x T (alg_c T a b) 0) - ip u (l41a_x T (alg_c T (b j) b) 0) = W a - W (b j) := by
  have hbj : T.dec (b j) = some j := (l41a_mem_acts T).1 (hb j)
  rw [k2_ip_frz T u W b hb hbell, k2_ip_frz T u W b hb hbell, k2_filter_child T ha,
    k2_filter_child T hbj, Finset.sum_insert (k2_not_anc_parent T ha),
    Finset.sum_insert (k2_not_anc_parent T hbj), alg_dl_some T W b ha, alg_dl_some T W b hbj]
  ring

noncomputable def k2W (u : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, T.dec (b j) = some j)
    (τ : Fin T.m) : ℝ :=
  u τ + ∑ j ∈ (Finset.univ.filter (fun j => T.parent j = τ)).attach, k2W u b hb (b j.1)
termination_by (Finset.univ.sup T.depth) + 1 - T.depth τ
decreasing_by
  have h1 := T.depth_lt (b j.1) j.1 (hb j.1)
  have h2 : T.parent j.1 = τ := (Finset.mem_filter.1 j.2).2
  have h3 : T.depth (b j.1) ≤ Finset.univ.sup T.depth := Finset.le_sup (Finset.mem_univ _)
  rw [h2] at h1
  omega

theorem k2W_bell (u : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, T.dec (b j) = some j)
    (τ : Fin T.m) : k2W T u b hb τ =
      u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), k2W T u b hb (b j) := by
  rw [k2W]
  congr 1
  exact Finset.sum_attach _ (fun j => k2W T u b hb (b j))

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

theorem k2_list_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem k2_list_finset_swap {α ι : Type} (s : Finset ι) (l : List α) (f : ι → α → ℝ) :
    ∑ j ∈ s, (l.map (f j)).sum = (l.map (fun t => ∑ j ∈ s, f j t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, Finset.sum_add_distrib, ih]

theorem k2_sum_filter_ne (n : ℕ) (i : Fin n) (f : Fin n → ℝ) :
    (((List.finRange n).filter (fun j => j ≠ i)).map f).sum = ∑ j ∈ Finset.univ.erase i, f j := by
  have h1 : ∀ l : List (Fin n), ((l.filter (fun j => j ≠ i)).map f).sum =
      (l.map (fun j => if j ≠ i then f j else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases h : a = i
      · subst h; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          if_false, List.map_cons, List.sum_cons, ih]; simp
      · simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true, if_true, List.map_cons,
          List.sum_cons, ih]
  rw [h1, ← Fin.sum_univ_def, ← Finset.sum_filter]
  congr 1
  ext j; simp

noncomputable def utR (Γ : EFG) (x : Γ.Profile) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ℝ :=
  (utConst Γ i σ : ℝ) + ((utTerms Γ i σ).map (fun p => (p.1 : ℝ) * x p.2.1 p.2.2)).sum

theorem utVec_cast (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    ((utVec Γ xq i σ : ℚ) : ℝ) = utR Γ (Γ.ofRat xq) i σ := by
  unfold utVec utR
  push_cast
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [EFG.ofRat]

noncomputable def refP (Γ : EFG) : Γ.Profile := fun j τ => (refStrat (Γ.T j) τ : ℝ)

theorem act0_mem (T : TFDP) (j : Fin T.k) : act0 T j ∈ T.acts j := by
  obtain ⟨σ, hσ⟩ := T.actions_nonempty j
  have hne : actL T j ≠ [] := by
    intro h
    have : σ ∈ actL T j := by simp [actL, hσ]
    rw [h] at this; simp at this
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ actL T j := by rw [hal]; simp
  have : act0 T j = a := by simp [act0, hal]
  rw [this, l41a_mem_acts]
  simpa [actL] using ha

theorem refP_mem (Γ : EFG) (j : Fin Γ.n) : refP Γ j ∈ (Γ.T j).seqPoly := by
  have : refP Γ j = l41a_x (Γ.T j) (act0 (Γ.T j)) 0 := by
    funext τ; exact k2_pureOf_eq _ _ τ
  rw [this]
  exact l41a_x_mem _ _ (act0_mem _) 0 (l41a_pure_nonneg _ _)

theorem utR_decomp (Γ : EFG) (x : Γ.Profile) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    utR Γ x i σ = ∑ j ∈ Finset.univ.erase i, Γ.uvec i (Function.update (refP Γ) j (x j)) σ -
      ((Γ.n : ℝ) - 2) * Γ.uvec i (refP Γ) σ := by
  unfold utR utConst utTerms EFG.uvec
  rw [k2_list_sum_flatMap, Rat.cast_list_sum, List.map_map, k2_list_finset_swap]
  have e1 : ∀ t : EFGTerm Γ.n Γ.T,
      ((((List.finRange Γ.n).filter (fun j => j ≠ i)).map (fun j =>
        (t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l),
          (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m)))).map
          (fun p => (p.1 : ℝ) * x p.2.1 p.2.2)).sum =
      ∑ j ∈ Finset.univ.erase i, (t.pay i : ℝ) *
        ∏ l ∈ Finset.univ.erase i, Function.update (refP Γ) j (x j) l (t.seq l) := by
    intro t
    rw [List.map_map, k2_sum_filter_ne]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_prod_erase _ _ hj, Function.update_self]
    have : ∏ l ∈ (Finset.univ.erase i).erase j, Function.update (refP Γ) j (x j) l (t.seq l) =
        ∏ l ∈ (Finset.univ.erase i).erase j, (refStrat (Γ.T l) (t.seq l) : ℝ) :=
      Finset.prod_congr rfl fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]; rfl
    simp only [Function.comp, this]
    push_cast
    ring
  have e2 : ((List.filter (fun t => decide (t.seq i = σ)) Γ.terms).map
      ((fun q : ℚ => (q : ℝ)) ∘ fun t =>
        -((Γ.n : ℚ) - 2) * t.pay i * ∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l))).sum =
      -(((Γ.n : ℝ) - 2) * ((List.filter (fun t => decide (t.seq i = σ)) Γ.terms).map
        (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, refP Γ j (t.seq j))).sum) := by
    rw [← neg_mul, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    simp [refP]
    ring
  rw [e2]
  rw [List.map_congr_left (fun t _ => e1 t)]
  ring

theorem ip_uvec (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (s : Fin (Γ.T i).m → ℝ) :
    ip (Γ.uvec i x) s = Γ.U i (Function.update x i s) := by
  have bridge : ∀ (l : List (EFGTerm Γ.n Γ.T)) (c : EFGTerm Γ.n Γ.T → ℝ),
      ip (fun σ => ((l.filter (fun t => t.seq i = σ)).map c).sum) s =
        (l.map fun t => c t * s (t.seq i)).sum := by
    intro l c
    unfold ip
    induction l with
    | nil => simp
    | cons t l ih =>
      have step (σ : Fin (Γ.T i).m) :
          (((t :: l).filter (fun z => z.seq i = σ)).map c).sum =
            (if t.seq i = σ then c t else 0) + ((l.filter (fun z => z.seq i = σ)).map c).sum := by
        by_cases h : t.seq i = σ <;> simp [h]
      simp only [step, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
      simp [ite_mul]
  unfold EFG.uvec
  rw [bridge Γ.terms (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))]
  unfold EFG.U
  congr 1
  apply List.map_congr_left
  intro t _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Function.update x i s j (t.seq j))
    (Finset.mem_univ i), Function.update_self]
  have hpe : ∏ j ∈ Finset.univ.erase i, Function.update x i s j (t.seq j) =
      ∏ j ∈ Finset.univ.erase i, x j (t.seq j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hpe]
  ring

theorem poly_ident (Γ : EFG) (hp : Γ.IsPolymatrix) (i : Fin Γ.n) (x : Γ.Profile)
    (hx : ∀ j, x j ∈ (Γ.T j).seqPoly) (y : Fin (Γ.T i).m → ℝ) (hy : y ∈ (Γ.T i).seqPoly) :
    ip (Γ.uvec i x) y = ip (utR Γ x i) y := by
  obtain ⟨A, hA⟩ := hp i
  set E := Finset.univ.erase i with hE
  let Bf : ∀ l : Fin Γ.n, (Fin (Γ.T l).m → ℝ) → ℝ := fun l w => ∑ σ, ∑ τ, A l σ τ * y σ * w τ
  have hU : ∀ z : Γ.Profile, (∀ j, z j ∈ (Γ.T j).seqPoly) → z i = y →
      Γ.U i z = ∑ l ∈ E, Bf l (z l) := by
    intro z hz hzi
    rw [hA z hz]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Bf, hzi]
  have hmem : ∀ (z : Γ.Profile) (j : Fin Γ.n) (w : Fin (Γ.T j).m → ℝ),
      (∀ j, z j ∈ (Γ.T j).seqPoly) → w ∈ (Γ.T j).seqPoly →
        ∀ l, Function.update z j w l ∈ (Γ.T l).seqPoly := by
    intro z j w hz hw l
    by_cases h : l = j
    · subst h; rw [Function.update_self]; exact hw
    · rw [Function.update_of_ne h]; exact hz l
  have hr := refP_mem Γ
  have h1 : ip (Γ.uvec i x) y = ∑ l ∈ E, Bf l (x l) := by
    rw [ip_uvec, hU _ (hmem x i y hx hy) (Function.update_self _ _ _)]
    exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have h2 : ip (utR Γ x i) y = ∑ j ∈ E, ip (Γ.uvec i (Function.update (refP Γ) j (x j))) y -
      ((Γ.n : ℝ) - 2) * ip (Γ.uvec i (refP Γ)) y := by
    have e : ∀ σ, utR Γ x i σ * y σ = (∑ j ∈ E, Γ.uvec i (Function.update (refP Γ) j (x j)) σ * y σ) -
        ((Γ.n : ℝ) - 2) * (Γ.uvec i (refP Γ) σ * y σ) := by
      intro σ; rw [utR_decomp, ← hE, sub_mul, Finset.sum_mul]; ring
    unfold ip
    rw [Finset.sum_congr rfl (fun σ _ => e σ), Finset.sum_sub_distrib, Finset.sum_comm, Finset.mul_sum]
  have h3 : ∀ j ∈ E, ip (Γ.uvec i (Function.update (refP Γ) j (x j))) y =
      Bf j (x j) + ∑ l ∈ E.erase j, Bf l (refP Γ l) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [ip_uvec, hU _ (hmem _ i y (hmem _ j (x j) hr (hx j)) hy) (Function.update_self _ _ _),
      ← Finset.add_sum_erase _ _ hj]
    rw [Function.update_of_ne hji, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    rw [Function.update_of_ne hli, Function.update_of_ne hlj]
  have h4 : ip (Γ.uvec i (refP Γ)) y = ∑ l ∈ E, Bf l (refP Γ l) := by
    rw [ip_uvec, hU _ (hmem _ i y hr hy) (Function.update_self _ _ _)]
    exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hcard : ((E.card : ℕ) : ℝ) = (Γ.n : ℝ) - 1 := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ Γ.n := Nat.one_le_iff_ne_zero.2 (fun h => by have := i.2; omega)
    push_cast [this]; ring
  set S := ∑ l ∈ E, Bf l (refP Γ l)
  have h5 : ∑ j ∈ E, ∑ l ∈ E.erase j, Bf l (refP Γ l) = ((E.card : ℕ) : ℝ) * S - S := by
    have : ∀ j ∈ E, ∑ l ∈ E.erase j, Bf l (refP Γ l) = S - Bf j (refP Γ j) := by
      intro j hj
      have := Finset.add_sum_erase E (fun l => Bf l (refP Γ l)) hj
      linarith
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_add_distrib, h5, h4, hcard]
  ring

theorem ustar_congr (T : TFDP) (u u' : Fin T.m → ℝ) (h : ∀ y ∈ T.seqPoly, ip u y = ip u' y)
    (σ : Fin T.m) : T.ustar u σ = T.ustar u' σ := by
  unfold TFDP.ustar
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (h y hy.1).symm⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, h y hy.1⟩

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

theorem off_add_le (Γ : EFG) (i : Fin Γ.n) : Γ.off i + (Γ.T i).m ≤ Γ.dim := by
  unfold EFG.off EFG.dim
  have hnot : i ∉ Finset.univ.filter (fun j : Fin Γ.n => j < i) := by simp
  have e := Finset.sum_insert (f := fun j : Fin Γ.n => (Γ.T j).m) hnot

  rw [add_comm, ← e]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem off_lt (Γ : EFG) {i i' : Fin Γ.n} (h : i < i') : Γ.off i + (Γ.T i).m ≤ Γ.off i' := by
  unfold EFG.off
  have hnot : i ∉ Finset.univ.filter (fun j : Fin Γ.n => j < i) := by simp
  have e := Finset.sum_insert (f := fun j : Fin Γ.n => (Γ.T j).m) hnot

  rw [add_comm, ← e]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases hj with rfl | hj
  · exact h
  · exact hj.trans h

def flat (Γ : EFG) (p : Σ i : Fin Γ.n, Fin (Γ.T i).m) : Fin Γ.dim :=
  ⟨Γ.off p.1 + p.2, lt_of_lt_of_le (by have := p.2.2; omega) (off_add_le Γ p.1)⟩

theorem flat_val (Γ : EFG) (p : Σ i : Fin Γ.n, Fin (Γ.T i).m) :
    ((flat Γ p : Fin Γ.dim) : ℕ) = Γ.off p.1 + p.2 := rfl

theorem flat_inj (Γ : EFG) : Function.Injective (flat Γ) := by
  rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
  have hv : Γ.off i + (σ : ℕ) = Γ.off i' + σ' := congrArg Fin.val h
  rcases lt_trichotomy i i' with hl | rfl | hl
  · have := off_lt Γ hl; have := σ.2; omega
  · have : σ = σ' := Fin.ext (by omega)
    subst this; rfl
  · have := off_lt Γ hl; have := σ'.2; omega

theorem flat_bij (Γ : EFG) : Function.Bijective (flat Γ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨flat_inj Γ, ?_⟩
  rw [Fintype.card_sigma, Fintype.card_fin]
  simp [EFG.dim]

noncomputable def flatE (Γ : EFG) : (Σ i : Fin Γ.n, Fin (Γ.T i).m) ≃ Fin Γ.dim :=
  Equiv.ofBijective _ (flat_bij Γ)

theorem flatE_apply (Γ : EFG) (p : Σ i : Fin Γ.n, Fin (Γ.T i).m) : flatE Γ p = flat Γ p := rfl

def profOf (Γ : EFG) (x : Fin Γ.dim → ℝ) : Γ.Profile := fun i σ => x (flat Γ ⟨i, σ⟩)

noncomputable def flatOf (Γ : EFG) (y : Γ.Profile) : Fin Γ.dim → ℝ :=
  fun c => y ((flatE Γ).symm c).1 ((flatE Γ).symm c).2

theorem profOf_flatOf (Γ : EFG) (y : Γ.Profile) : profOf Γ (flatOf Γ y) = y := by
  funext i σ
  simp only [profOf, flatOf]
  rw [← flatE_apply, Equiv.symm_apply_apply]

theorem sum_flat (Γ : EFG) (f : Fin Γ.dim → ℝ) :
    ∑ c, f c = ∑ i, ∑ σ : Fin (Γ.T i).m, f (flat Γ ⟨i, σ⟩) := by
  rw [← Equiv.sum_comp (flatE Γ), Fintype.sum_sigma]
  rfl

noncomputable def dotR (Γ : EFG) (a : Fin Γ.dim → ℚ) (x : Fin Γ.dim → ℝ) : ℝ := ∑ c, (a c : ℝ) * x c

theorem dotR_add (Γ : EFG) (a b : Fin Γ.dim → ℚ) (x : Fin Γ.dim → ℝ) :
    dotR Γ (a + b) x = dotR Γ a x + dotR Γ b x := by
  unfold dotR; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by simp [add_mul]

theorem dotR_neg (Γ : EFG) (a : Fin Γ.dim → ℚ) (x : Fin Γ.dim → ℝ) :
    dotR Γ (-a) x = -dotR Γ a x := by
  unfold dotR; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by simp

theorem dotR_sub (Γ : EFG) (a b : Fin Γ.dim → ℚ) (x : Fin Γ.dim → ℝ) :
    dotR Γ (a - b) x = dotR Γ a x - dotR Γ b x := by
  rw [sub_eq_add_neg, dotR_add, dotR_neg]; ring

theorem dotR_zero (Γ : EFG) (x : Fin Γ.dim → ℝ) : dotR Γ 0 x = 0 := by simp [dotR]

theorem dotR_sum {α : Type} (Γ : EFG) (s : Finset α) (a : α → Fin Γ.dim → ℚ) (x : Fin Γ.dim → ℝ) :
    dotR Γ (∑ k ∈ s, a k) x = ∑ k ∈ s, dotR Γ (a k) x := by
  unfold dotR
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp [Finset.sum_mul]

theorem dotR_unit (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) (x : Fin Γ.dim → ℝ) :
    dotR Γ (unitR Γ i σ) x = profOf Γ x i σ := by
  unfold dotR unitR profOf
  have : ∀ c : Fin Γ.dim, (((if (c : ℕ) = Γ.off i + σ then 1 else 0 : ℚ)) : ℝ) * x c =
      if c = flat Γ ⟨i, σ⟩ then x c else 0 := by
    intro c
    by_cases h : c = flat Γ ⟨i, σ⟩
    · rw [if_pos h, if_pos (by rw [h, flat_val])]; simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext (by rw [flat_val]; exact h')))]; simp
  rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_ite_eq']
  simp

theorem dotR_utRow (Γ : EFG) (i : Fin Γ.n) (v : Fin (Γ.T i).m → ℚ) (x : Fin Γ.dim → ℝ) :
    dotR Γ (utRow Γ i v).1 x =
      ∑ σ, (v σ : ℝ) * ((utTerms Γ i σ).map (fun p => (p.1 : ℝ) * profOf Γ x p.2.1 p.2.2)).sum := by
  unfold dotR utRow
  simp only
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have key : ∀ (L : List (ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m))),
      ∑ c : Fin Γ.dim, ((L.filter (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ))).map
        (fun p => (p.1 : ℝ))).sum * x c = (L.map (fun p => (p.1 : ℝ) * profOf Γ x p.2.1 p.2.2)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      have step : ∀ c : Fin Γ.dim, (((p :: L).filter (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ))).map
          (fun p => (p.1 : ℝ))).sum * x c =
          (if c = flat Γ p.2 then (p.1 : ℝ) * x c else 0) +
            ((L.filter (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ))).map (fun p => (p.1 : ℝ))).sum * x c := by
        intro c
        by_cases h : c = flat Γ p.2
        · have h' : Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ) := by rw [h, flat_val]
          rw [if_pos h, List.filter_cons, if_pos (by simpa using h')]
          simp [add_mul]
        · have h' : ¬ Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ) := fun e => h (Fin.ext (by rw [flat_val]; exact e.symm))
          rw [if_neg h, List.filter_cons, if_neg (by simpa using h')]
          simp
      rw [Finset.sum_congr rfl fun c _ => step c, Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
      simp [profOf]
  have := key (utTerms Γ i σ)
  rw [← this]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [List.map_map]
  rfl

theorem utRow_sem (Γ : EFG) (i : Fin Γ.n) (v : Fin (Γ.T i).m → ℚ) (x : Fin Γ.dim → ℝ) :
    dotR Γ (utRow Γ i v).1 x - ((utRow Γ i v).2.2.1 : ℝ) =
      ip (utR Γ (profOf Γ x) i) (fun σ => (v σ : ℝ)) := by
  rw [dotR_utRow]
  unfold ip utR utRow
  simp only
  push_cast
  rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem bestAct_eq (T : TFDP) (u : Fin T.m → ℚ) (j : Fin T.k) : bestAct T u j = alg_bF T u T.m j := by
  unfold bestAct
  have h := alg_bestF T u j
  rw [dif_pos (by rw [h]; exact (alg_bF T u T.m j).2)]
  exact Fin.ext h

theorem bestAct_dec (T : TFDP) (u : Fin T.m → ℚ) (j : Fin T.k) : T.dec (bestAct T u j) = some j := by
  rw [bestAct_eq]; exact alg_bF_dec T u T.m j

theorem bestAct_mem (T : TFDP) (u : Fin T.m → ℚ) (j : Fin T.k) : bestAct T u j ∈ T.acts j :=
  (l41a_mem_acts T).2 (bestAct_dec T u j)

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

def rowOK (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) (r : RowT Γ) : Prop :=
  dotR Γ r.1 x + (ε : ℝ) * dotR Γ r.2.1 x ≤ (r.2.2.1 : ℝ) + (r.2.2.2.1 : ℝ) * (ε : ℝ) ^ r.2.2.2.2

theorem mem_extPoly (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℚ) (x : Fin Γ.dim → ℝ) :
    x ∈ extPoly Γ xq ε ↔ ∀ r ∈ extRowsT Γ xq, rowOK Γ (ε : ℝ) x r := by
  unfold extPoly extRows
  simp only [Set.mem_setOf_eq, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun r _ => ?_
  unfold rowOK evalRow dotR
  have e : ∑ c, ((r.1 c + ε * r.2.1 c : ℚ) : ℝ) * x c =
      ∑ c, (r.1 c : ℝ) * x c + (ε : ℝ) * ∑ c, (r.2.1 c : ℝ) * x c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast; ring
  simp only
  rw [e]
  push_cast
  exact Iff.rfl

theorem ok_lin (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) (a : Fin Γ.dim → ℚ) (β : ℚ) :
    rowOK Γ ε x (a, 0, β, 0, 0) ↔ dotR Γ a x ≤ β := by
  unfold rowOK; simp [dotR_zero]

theorem ok_zero (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) : rowOK Γ ε x (zeroRow Γ) := by
  show rowOK Γ ε x (0, 0, 0, 0, 0)
  rw [ok_lin, dotR_zero]; simp

theorem ok_ut (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) (i : Fin Γ.n) (v : Fin (Γ.T i).m → ℚ) :
    rowOK Γ ε x (utRow Γ i v) ↔ ip (utR Γ (profOf Γ x) i) (fun σ => (v σ : ℝ)) ≤ 0 := by
  show rowOK Γ ε x ((utRow Γ i v).1, 0, (utRow Γ i v).2.2.1, 0, 0) ↔ _
  rw [ok_lin]
  have := utRow_sem Γ i v x
  constructor <;> intro h <;> linarith

theorem ok_floor (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    rowOK Γ ε x (-unitR Γ i σ, 0, 0, -(1 / 2) ^ (Γ.T i).m, (Γ.T i).m) ↔
      ((ε : ℝ) / 2) ^ (Γ.T i).m ≤ profOf Γ x i σ := by
  unfold rowOK
  simp only [dotR_neg, dotR_unit, dotR_zero]
  push_cast
  have e : ((ε : ℝ) / 2) ^ (Γ.T i).m = (1 / 2) ^ (Γ.T i).m * (ε : ℝ) ^ (Γ.T i).m := by
    rw [← mul_pow]; ring
  rw [e]
  constructor <;> intro h <;> linarith

theorem ok_ratio (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) (i : Fin Γ.n) (σ σ' : Fin (Γ.T i).m) :
    rowOK Γ ε x (unitR Γ i σ, -unitR Γ i σ', 0, 0, 0) ↔
      profOf Γ x i σ ≤ (ε : ℝ) * profOf Γ x i σ' := by
  unfold rowOK
  simp only [dotR_neg, dotR_unit]
  push_cast
  constructor <;> intro h <;> linarith

theorem dotR_flow (Γ : EFG) (x : Fin Γ.dim → ℝ) (i : Fin Γ.n) (j : Fin (Γ.T i).k) :
    dotR Γ (unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, unitR Γ i a) x =
      profOf Γ x i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, profOf Γ x i a := by
  rw [dotR_sub, dotR_sum, dotR_unit]
  simp only [dotR_unit]

theorem ip_cast_sub {m : ℕ} (U : Fin m → ℝ) (v w : Fin m → ℚ) :
    ip U (fun τ => (((v - w) τ : ℚ) : ℝ)) = ip U (fun τ => (v τ : ℝ)) - ip U (fun τ => (w τ : ℝ)) := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun τ _ => by simp [mul_sub]

section mem
variable (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (i : Fin Γ.n)

theorem mem_root1 : (unitR Γ i (Γ.T i).root, 0, 1, 0, 0) ∈ playerRows Γ xq i := by
  dsimp only [playerRows]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by simp))))

theorem mem_root2 : (-unitR Γ i (Γ.T i).root, 0, -1, 0, 0) ∈ playerRows Γ xq i := by
  dsimp only [playerRows]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by simp))))

theorem mem_flow1 (j : Fin (Γ.T i).k) :
    (unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, unitR Γ i a, 0, 0, 0, 0) ∈
      playerRows Γ xq i := by
  dsimp only [playerRows]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange _, by simp⟩))))

theorem mem_flow2 (j : Fin (Γ.T i).k) :
    (-(unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, unitR Γ i a), 0, 0, 0, 0) ∈
      playerRows Γ xq i := by
  dsimp only [playerRows]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange _, by simp⟩))))

theorem mem_floor (σ : Fin (Γ.T i).m) :
    (-unitR Γ i σ, 0, 0, -(1 / 2) ^ (Γ.T i).m, (Γ.T i).m) ∈ playerRows Γ xq i := by
  dsimp only [playerRows]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨σ, List.mem_finRange _, rfl⟩)))

theorem mem_bell (σ : Fin (Γ.T i).m) (j : Fin (Γ.T i).k) (h : (Γ.T i).dec σ = some j) :
    utRow Γ i (frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) σ -
      frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) (bestAct (Γ.T i) (utVec Γ xq i) j)) ∈
      playerRows Γ xq i := by
  dsimp only [playerRows]
  refine List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.2 ⟨σ, List.mem_finRange _, ?_⟩))
  simp only [h]

theorem mem_ord (σ σ' : Fin (Γ.T i).m) :
    let T := Γ.T i
    let u := utVec Γ xq i
    let b := bestAct T u
    let s := frz T b
    let val : Fin T.m → ℚ := fun σ => ∑ τ, u τ * s σ τ
    (if val σ ≤ val σ' then utRow Γ i (s σ - s σ') else zeroRow Γ) ∈ playerRows Γ xq i ∧
    (if val σ' ≤ val σ then utRow Γ i (s σ' - s σ) else zeroRow Γ) ∈ playerRows Γ xq i ∧
    (if val σ < val σ' then (unitR Γ i σ, -unitR Γ i σ', 0, 0, 0) else zeroRow Γ) ∈
      playerRows Γ xq i := by
  dsimp only [playerRows]
  refine ⟨?_, ?_, ?_⟩ <;>
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨σ, List.mem_finRange _,
    List.mem_flatMap.2 ⟨σ', List.mem_finRange _, by simp⟩⟩)

end mem

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext

theorem rows_seq (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℝ) (hε : 0 < ε)
    (x : Fin Γ.dim → ℝ) (hP : ∀ i, ∀ r ∈ playerRows Γ xq i, rowOK Γ ε x r) (i : Fin Γ.n) :
    profOf Γ x i ∈ (Γ.T i).seqPoly ∧ ∀ σ, (ε / 2) ^ (Γ.T i).m ≤ profOf Γ x i σ := by
  have hfl : ∀ σ, (ε / 2) ^ (Γ.T i).m ≤ profOf Γ x i σ :=
    fun σ => (ok_floor Γ ε x i σ).1 (hP i _ (mem_floor Γ xq i σ))
  refine ⟨⟨?_, fun j => ?_, fun σ => le_trans (by positivity) (hfl σ)⟩, hfl⟩
  · have h1 := (ok_lin Γ ε x _ _).1 (hP i _ (mem_root1 Γ xq i))
    have h2 := (ok_lin Γ ε x _ _).1 (hP i _ (mem_root2 Γ xq i))
    rw [dotR_unit] at h1
    rw [dotR_neg, dotR_unit] at h2
    push_cast at h1 h2
    linarith
  · have h1 := (ok_lin Γ ε x _ _).1 (hP i _ (mem_flow1 Γ xq i j))
    have h2 := (ok_lin Γ ε x _ _).1 (hP i _ (mem_flow2 Γ xq i j))
    rw [dotR_flow] at h1
    rw [dotR_neg, dotR_flow] at h2
    push_cast at h1 h2
    linarith

theorem rows_sound (Γ : EFG) (hp : Γ.IsPolymatrix) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℝ)
    (hε : 0 < ε) (x : Fin Γ.dim → ℝ) (hx : ∀ r ∈ extRowsT Γ xq, rowOK Γ ε x r) :
    Γ.IsEpsSeqProperEqFloor ε (profOf Γ x) := by
  have hP : ∀ i, ∀ r ∈ playerRows Γ xq i, rowOK Γ ε x r := fun i r hr =>
    hx r (List.mem_flatMap.2 ⟨i, List.mem_finRange _, hr⟩)
  have hseq : ∀ j, profOf Γ x j ∈ (Γ.T j).seqPoly := fun j => (rows_seq Γ xq ε hε x hP j).1
  intro i
  refine ⟨hseq i, (rows_seq Γ xq ε hε x hP i).2, ?_⟩
  intro σ σ' hlt
  have hbd : ∀ j, (Γ.T i).dec (bestAct (Γ.T i) (utVec Γ xq i) j) = some j := bestAct_dec _ _
  have hbm : ∀ j, bestAct (Γ.T i) (utVec Γ xq i) j ∈ (Γ.T i).acts j := bestAct_mem _ _
  have hbell := k2W_bell (Γ.T i) (utR Γ (profOf Γ x) i) _ hbd
  have hmax : ∀ j, ∀ a ∈ (Γ.T i).acts j,
      k2W (Γ.T i) (utR Γ (profOf Γ x) i) _ hbd a ≤
        k2W (Γ.T i) (utR Γ (profOf Γ x) i) _ hbd (bestAct (Γ.T i) (utVec Γ xq i) j) := by
    intro j a ha
    have hda := (l41a_mem_acts _).1 ha
    have hrow := (ok_ut Γ ε x i _).1 (hP i _ (mem_bell Γ xq i a j hda))
    have hd := k2_bell_diff (Γ.T i) (utR Γ (profOf Γ x) i) _ _ hbm hbell hda
    rw [← k2_frz_eq, ← k2_frz_eq] at hd
    rw [ip_cast_sub] at hrow
    linarith
  have hus : ∀ τ, (Γ.T i).ustar (Γ.uvec i (profOf Γ x)) τ =
      ip (utR Γ (profOf Γ x) i)
        (fun ρ => (frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) τ ρ : ℝ)) := by
    intro τ
    rw [ustar_congr (Γ.T i) _ (utR Γ (profOf Γ x) i)
      (fun z hz => poly_ident Γ hp i (profOf Γ x) hseq z hz),
      k2_ustar_frz (Γ.T i) _ _ _ hbm hmax hbell, k2_frz_eq]
  rw [hus, hus] at hlt
  obtain ⟨_, h2, h3⟩ := mem_ord Γ xq i σ σ'
  by_cases hv : (∑ τ, utVec Γ xq i τ * frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) σ' τ) ≤
      ∑ τ, utVec Γ xq i τ * frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) σ τ
  · have hrow := hP i _ h2
    simp only [if_pos hv] at hrow
    rw [ok_ut, ip_cast_sub] at hrow
    linarith
  · have hrow := hP i _ h3
    simp only [if_pos (lt_of_not_ge hv)] at hrow
    exact (ok_ratio Γ ε x i σ σ').1 hrow

theorem rows_bdd (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℝ) (hε : 0 < ε)
    (x : Fin Γ.dim → ℝ) (hx : ∀ r ∈ extRowsT Γ xq, rowOK Γ ε x r) (c : Fin Γ.dim) : |x c| ≤ 1 := by
  have hP : ∀ i, ∀ r ∈ playerRows Γ xq i, rowOK Γ ε x r := fun i r hr =>
    hx r (List.mem_flatMap.2 ⟨i, List.mem_finRange _, hr⟩)
  obtain ⟨p, rfl⟩ := (flat_bij Γ).2 c
  have hs := (rows_seq Γ xq ε hε x hP p.1).1
  have h1 := l41a_le_one _ hs p.2
  have h0 := hs.2.2 p.2
  simp only [profOf] at h1 h0
  rw [abs_le]; constructor <;> linarith

theorem ok_of_le (Γ : EFG) (ε : ℝ) (x : Fin Γ.dim → ℝ) (a : Fin Γ.dim → ℚ) (β : ℚ)
    (h : dotR Γ a x ≤ β) : rowOK Γ ε x (a, 0, β, 0, 0) := (ok_lin Γ ε x a β).2 h

theorem rows_complete (Γ : EFG) (hp : Γ.IsPolymatrix) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (ε : ℚ)
    (h : Γ.IsEpsSeqProperEqFloor (ε : ℝ) (Γ.ofRat xq)) :
    flatOf Γ (Γ.ofRat xq) ∈ extPoly Γ xq ε := by
  rw [mem_extPoly]
  intro r hr
  obtain ⟨i, -, hr⟩ := List.mem_flatMap.1 hr
  have hy : profOf Γ (flatOf Γ (Γ.ofRat xq)) = Γ.ofRat xq := profOf_flatOf Γ _
  have hseq : ∀ j, Γ.ofRat xq j ∈ (Γ.T j).seqPoly := fun j => (h j).1
  have hU : utR Γ (profOf Γ (flatOf Γ (Γ.ofRat xq))) i = fun τ => (utVec Γ xq i τ : ℝ) := by
    rw [hy]; funext τ; rw [utVec_cast]
  have hbA : bestAct (Γ.T i) (utVec Γ xq i) = alg_bF (Γ.T i) (utVec Γ xq i) (Γ.T i).m :=
    funext (bestAct_eq _ _)
  have hbd : ∀ j, (Γ.T i).dec (bestAct (Γ.T i) (utVec Γ xq i) j) = some j := bestAct_dec _ _
  have hbm : ∀ j, bestAct (Γ.T i) (utVec Γ xq i) j ∈ (Γ.T i).acts j := bestAct_mem _ _
  have hbell : ∀ τ : Fin (Γ.T i).m, (Wv (dataOf (Γ.T i) (utVec Γ xq i)) (τ : ℕ) : ℝ) =
      utR Γ (profOf Γ (flatOf Γ (Γ.ofRat xq))) i τ + ∑ j ∈ Finset.univ.filter
        (fun j => (Γ.T i).parent j = τ),
        (Wv (dataOf (Γ.T i) (utVec Γ xq i)) ((bestAct (Γ.T i) (utVec Γ xq i) j : Fin _) : ℕ) : ℝ) := by
    intro τ
    rw [hU, hbA, alg_bell]
    push_cast; rfl
  have hmax : ∀ j, ∀ a ∈ (Γ.T i).acts j, (Wv (dataOf (Γ.T i) (utVec Γ xq i)) (a : ℕ) : ℝ) ≤
      (Wv (dataOf (Γ.T i) (utVec Γ xq i)) ((bestAct (Γ.T i) (utVec Γ xq i) j : Fin _) : ℕ) : ℝ) := by
    intro j a ha
    rw [hbA]
    exact_mod_cast alg_Wmax _ _ j a ((l41a_mem_acts _).1 ha)
  have hipv : ∀ σ, ip (utR Γ (profOf Γ (flatOf Γ (Γ.ofRat xq))) i)
      (fun ρ => (frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) σ ρ : ℝ)) =
      ((∑ τ, utVec Γ xq i τ * frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) σ τ : ℚ) : ℝ) := by
    intro σ
    rw [hU]; unfold ip; push_cast; rfl
  have hus : ∀ τ, (Γ.T i).ustar (Γ.uvec i (Γ.ofRat xq)) τ =
      ((∑ ρ, utVec Γ xq i ρ * frz (Γ.T i) (bestAct (Γ.T i) (utVec Γ xq i)) τ ρ : ℚ) : ℝ) := by
    intro τ
    rw [← hipv, k2_frz_eq, ← k2_ustar_frz (Γ.T i) _
      (fun τ : Fin (Γ.T i).m => (Wv (dataOf (Γ.T i) (utVec Γ xq i)) (τ : ℕ) : ℝ)) _ hbm hmax hbell, hy]
    exact ustar_congr (Γ.T i) _ _ (fun z hz => poly_ident Γ hp i _ hseq z hz) τ
  dsimp only [playerRows] at hr
  simp only [List.mem_append] at hr
  rcases hr with (((hr | hr) | hr) | hr) | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · apply ok_of_le; rw [dotR_unit, hy]; push_cast
      exact le_of_eq (hseq i).1
    · apply ok_of_le; rw [dotR_neg, dotR_unit, hy]; push_cast
      have := (hseq i).1; simp only [EFG.ofRat] at this ⊢; linarith
  · obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hf := (hseq i).2.1 j
    rcases hr with rfl | rfl
    · apply ok_of_le; rw [dotR_flow, hy]; push_cast; linarith
    · apply ok_of_le; rw [dotR_neg, dotR_flow, hy]; push_cast; linarith
  · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hr
    rw [ok_floor, hy]
    exact (h i).2.1 σ
  · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hr
    split
    · exact ok_zero Γ ε _
    · rename_i j hd
      rw [ok_ut, ip_cast_sub]
      have hd' := k2_bell_diff (Γ.T i) _ _ _ hbm hbell hd
      rw [← k2_frz_eq, ← k2_frz_eq] at hd'
      have := hmax j σ ((l41a_mem_acts _).2 hd)
      linarith
  · obtain ⟨σ, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨σ', -, hr⟩ := List.mem_flatMap.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · split_ifs with hv
      · rw [ok_ut, ip_cast_sub, hipv, hipv]; exact_mod_cast sub_nonpos.2 hv
      · exact ok_zero Γ ε _
    · split_ifs with hv
      · rw [ok_ut, ip_cast_sub, hipv, hipv]; exact_mod_cast sub_nonpos.2 hv
      · exact ok_zero Γ ε _
    · split_ifs with hv
      · rw [ok_ratio, hy]
        apply (h i).2.2
        rw [hus, hus]; exact_mod_cast hv
      · exact ok_zero Γ ε _

end K2A
end ProperEqExtensive
end

section
open Classical Polynomial

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext PPADRed.K2

def IsI (q : ℚ) : Prop := ∃ z : ℤ, q = z

noncomputable def zI (L : ℕ) (q : ℚ) : ℤ := ((L : ℚ) * q).num

theorem zI_spec (L : ℕ) (q : ℚ) (h : IsI ((L : ℚ) * q)) : ((zI L q : ℤ) : ℚ) = L * q := by
  obtain ⟨z, hz⟩ := h; unfold zI; rw [hz]; simp

theorem zI_specR (L : ℕ) (q : ℚ) (h : IsI ((L : ℚ) * q)) : ((zI L q : ℤ) : ℝ) = L * (q : ℝ) := by
  have := zI_spec L q h
  have h2 : (((zI L q : ℤ) : ℚ) : ℝ) = (((L : ℚ) * q : ℚ) : ℝ) := by rw [this]
  push_cast at h2; exact h2

def EntGood (L K : ℕ) (q : ℚ) : Prop := IsI ((L : ℚ) * q) ∧ |(L : ℚ) * q| ≤ K

def RowGood (Γ : EFG) (L K : ℕ) (r : RowT Γ) : Prop :=
  (∀ c, EntGood L K (r.1 c)) ∧ (∀ c, EntGood L K (r.2.1 c)) ∧ EntGood L K r.2.2.1 ∧
    EntGood L K r.2.2.2.1

noncomputable def ApT (Γ : EFG) (L : ℕ) (r : RowT Γ) (c : Fin Γ.dim) : ℤ[X] :=
  C (zI L (r.1 c)) + C (zI L (r.2.1 c)) * X ^ 1

noncomputable def bpT (Γ : EFG) (L : ℕ) (r : RowT Γ) : ℤ[X] :=
  C (zI L r.2.2.1) + C (zI L r.2.2.2.1) * X ^ r.2.2.2.2

theorem zI_abs (L K : ℕ) (q : ℚ) (h : EntGood L K q) : |zI L q| ≤ (K : ℤ) := by
  have e := zI_spec L q h.1
  have h2 : |((zI L q : ℤ) : ℚ)| ≤ (K : ℚ) := by rw [e]; exact h.2
  exact_mod_cast h2

theorem l1_ApT (Γ : EFG) (L K : ℕ) (r : RowT Γ) (hr : RowGood Γ L K r) (c : Fin Γ.dim) :
    l1 (ApT Γ L r c) ≤ ((2 * K : ℕ) : ℤ) := by
  unfold ApT
  refine (l1_add _ _).trans ?_
  rw [l1_C, l1_C_mul_X_pow]
  have := zI_abs L K _ (hr.1 c)
  have := zI_abs L K _ (hr.2.1 c)
  push_cast; linarith

theorem l1_bpT (Γ : EFG) (L K : ℕ) (r : RowT Γ) (hr : RowGood Γ L K r) :
    l1 (bpT Γ L r) ≤ ((2 * K : ℕ) : ℤ) := by
  unfold bpT
  refine (l1_add _ _).trans ?_
  rw [l1_C, l1_C_mul_X_pow]
  have := zI_abs L K _ hr.2.2.1
  have := zI_abs L K _ hr.2.2.2
  push_cast; linarith

theorem ev_ApT (Γ : EFG) (L K : ℕ) (r : RowT Γ) (hr : RowGood Γ L K r) (t : ℝ) (c : Fin Γ.dim) :
    ev t (ApT Γ L r c) = L * ((r.1 c : ℝ) + t * (r.2.1 c : ℝ)) := by
  unfold ApT
  rw [map_add, map_mul, map_pow, ev_C, ev_C, ev_X, zI_specR L _ (hr.1 c).1,
    zI_specR L _ (hr.2.1 c).1]
  ring

theorem ev_bpT (Γ : EFG) (L K : ℕ) (r : RowT Γ) (hr : RowGood Γ L K r) (t : ℝ) :
    ev t (bpT Γ L r) = L * ((r.2.2.1 : ℝ) + (r.2.2.2.1 : ℝ) * t ^ r.2.2.2.2) := by
  unfold bpT
  rw [map_add, map_mul, map_pow, ev_C, ev_C, ev_X, zI_specR L _ hr.2.2.1.1,
    zI_specR L _ hr.2.2.2.1]
  ring

theorem row_ev_iff (Γ : EFG) (L K : ℕ) (hL : 1 ≤ L) (r : RowT Γ) (hr : RowGood Γ L K r) (t : ℝ)
    (x : Fin Γ.dim → ℝ) :
    (∑ c, ev t (ApT Γ L r c) * x c ≤ ev t (bpT Γ L r)) ↔ rowOK Γ t x r := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e : ∑ c, ev t (ApT Γ L r c) * x c = L * (dotR Γ r.1 x + t * dotR Γ r.2.1 x) := by
    simp_rw [ev_ApT Γ L K r hr]
    unfold dotR
    rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e, ev_bpT Γ L K r hr]
  unfold rowOK
  constructor
  · intro h; exact le_of_mul_le_mul_left h hL'
  · intro h; exact mul_le_mul_of_nonneg_left h hL'.le

noncomputable def ApL (Γ : EFG) (L : ℕ) (rows : List (RowT Γ)) (r : Fin rows.length)
    (c : Fin Γ.dim) : ℤ[X] := ApT Γ L (rows.get r) c

noncomputable def bpL (Γ : EFG) (L : ℕ) (rows : List (RowT Γ)) (r : Fin rows.length) : ℤ[X] :=
  bpT Γ L (rows.get r)

theorem rowsSet_eq (Γ : EFG) (L K : ℕ) (hL : 1 ≤ L) (rows : List (RowT Γ))
    (hg : ∀ r ∈ rows, RowGood Γ L K r) (t : ℝ) :
    rowsSet (ApL Γ L rows) (bpL Γ L rows) t = {x | ∀ r ∈ rows, rowOK Γ t x r} := by
  ext x
  simp only [rowsSet, Set.mem_setOf_eq, ApL, bpL]
  constructor
  · intro h r hr
    obtain ⟨k, rfl⟩ := List.get_of_mem hr
    exact (row_ev_iff Γ L K hL _ (hg _ hr) t x).1 (h k)
  · intro h k
    exact (row_ev_iff Γ L K hL _ (hg _ (List.get_mem _ _)) t x).2 (h _ (List.get_mem _ _))

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext PPADRed.K2

theorem lq_sum_le {α : Type} (l : List α) (f g : α → ℚ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem lq_abs_sum {α : Type} (l : List α) (f : α → ℚ) :
    |(l.map f).sum| ≤ (l.map (fun a => |f a|)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem lq_nonneg {α : Type} (l : List α) (f : α → ℚ) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem lq_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → ℚ) (h : ∀ a ∈ l, 0 ≤ f a) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    rw [List.filter_cons]
    split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> linarith

theorem lq_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem lq_le_len {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun b hb => h b (by simp [hb])
    have := h a (by simp)
    push_cast; linarith

theorem lq_fiber {α : Type} {m : ℕ} (l : List α) (g : α → Fin m) (f : α → ℚ) :
    ∑ σ : Fin m, ((l.filter (fun t => g t = σ)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : ∀ σ : Fin m, (((a :: l).filter (fun t => g t = σ)).map f).sum =
        (if g a = σ then f a else 0) + ((l.filter (fun t => g t = σ)).map f).sum := by
      intro σ
      rw [List.filter_cons]
      by_cases h : g a = σ
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp

theorem IsI.int (z : ℤ) : IsI (z : ℚ) := ⟨z, rfl⟩

theorem IsI.add {a b : ℚ} (ha : IsI a) (hb : IsI b) : IsI (a + b) := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x + y, by push_cast; ring⟩

theorem IsI.mul {a b : ℚ} (ha : IsI a) (hb : IsI b) : IsI (a * b) := by
  obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x * y, by push_cast; ring⟩

theorem IsI.neg {a : ℚ} (ha : IsI a) : IsI (-a) := by
  obtain ⟨x, rfl⟩ := ha; exact ⟨-x, by push_cast; ring⟩

theorem IsI.fsum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsI (f i)) :
    IsI (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsI.fprod {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsI (f i)) :
    IsI (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsI.lsum {α : Type} (l : List α) (f : α → ℚ) (h : ∀ a ∈ l, IsI (f a)) :
    IsI ((l.map f).sum) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem IsI_dvd (n : ℕ) (q : ℚ) (h : q.den ∣ n) : IsI ((n : ℚ) * q) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k * q.num, ?_⟩
  rw [hk]; push_cast
  rw [mul_comm (q.den : ℚ) k, mul_assoc, Rat.den_mul_eq_num]

def Dg (Γ : EFG) : ℕ := (Γ.terms.map (fun t => ∏ i, (t.pay i).den)).prod

def Pn (Γ : EFG) : ℕ := (Γ.terms.map (fun t => ∑ i, (t.pay i).num.natAbs)).sum

def Lg (Γ : EFG) : ℕ := Dg Γ * 2 ^ Γ.dim

def Kg (Γ : EFG) : ℕ := Lg Γ * (1 + Γ.dim + Γ.n * Pn Γ)

theorem Dg_pos (Γ : EFG) : 0 < Dg Γ := by
  unfold Dg
  apply List.prod_pos
  intro a ha
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
  exact Finset.prod_pos fun i _ => (t.pay i).den_pos

theorem Lg_pos (Γ : EFG) : 1 ≤ Lg Γ := by
  unfold Lg; have := Dg_pos Γ; have : 0 < 2 ^ Γ.dim := by positivity
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem Kg_pos (Γ : EFG) : 1 ≤ Kg Γ := by
  unfold Kg; have := Lg_pos Γ
  calc 1 ≤ Lg Γ := this
    _ ≤ Lg Γ * (1 + Γ.dim + Γ.n * Pn Γ) := Nat.le_mul_of_pos_right _ (by omega)

theorem den_dvd_Lg (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (ht : t ∈ Γ.terms) (i : Fin Γ.n) :
    (t.pay i).den ∣ Lg Γ := by
  unfold Lg Dg
  exact ((Finset.dvd_prod_of_mem (fun i => (t.pay i).den) (Finset.mem_univ i)).trans
    (List.dvd_prod (List.mem_map.2 ⟨t, ht, rfl⟩))).trans (Dvd.intro _ rfl)

theorem pay_int (Γ : EFG) (t : EFGTerm Γ.n Γ.T) (ht : t ∈ Γ.terms) (i : Fin Γ.n) :
    IsI ((Lg Γ : ℚ) * t.pay i) := IsI_dvd _ _ (den_dvd_Lg Γ t ht i)

theorem m_le_dim (Γ : EFG) (i : Fin Γ.n) : (Γ.T i).m ≤ Γ.dim :=
  Finset.single_le_sum (f := fun j => (Γ.T j).m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem rat_abs_le (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have e : |q| * q.den = q.num.natAbs := by
    rw [← abs_of_pos (show (0 : ℚ) < q.den by positivity), ← abs_mul, Rat.mul_den_eq_num,
      Nat.cast_natAbs, Int.cast_abs]
  nlinarith [abs_nonneg q]

theorem pay_le_Pn (Γ : EFG) (i : Fin Γ.n) :
    (Γ.terms.map (fun t => |t.pay i|)).sum ≤ (Pn Γ : ℚ) := by
  unfold Pn
  rw [Nat.cast_list_sum, List.map_map]
  apply lq_sum_le
  intro t _
  simp only [Function.comp, Nat.cast_sum]
  have h1 : |t.pay i| ≤ ((t.pay i).num.natAbs : ℚ) := rat_abs_le _
  exact h1.trans (Finset.single_le_sum (f := fun j => (((t.pay j).num.natAbs : ℕ) : ℚ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))

theorem pureOf_01 (T : TFDP) (c : Fin T.k → Fin T.m) (τ : Fin T.m) :
    pureOf T c τ = 0 ∨ pureOf T c τ = 1 := by
  unfold pureOf; split_ifs <;> simp

theorem pureOf_int (T : TFDP) (c : Fin T.k → Fin T.m) (τ : Fin T.m) : IsI (pureOf T c τ) := by
  rcases pureOf_01 T c τ with h | h <;> rw [h]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem prodRef_int (Γ : EFG) (s : Finset (Fin Γ.n)) (t : EFGTerm Γ.n Γ.T) :
    IsI (∏ l ∈ s, refStrat (Γ.T l) (t.seq l)) :=
  IsI.fprod _ _ fun l _ => pureOf_int _ _ _

theorem prodRef_abs (Γ : EFG) (s : Finset (Fin Γ.n)) (t : EFGTerm Γ.n Γ.T) :
    |∏ l ∈ s, refStrat (Γ.T l) (t.seq l)| ≤ 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro l _
  rcases pureOf_01 (Γ.T l) (act0 (Γ.T l)) (t.seq l) with h | h <;>
    simp only [refStrat, h] <;> simp

theorem utTerms_mem (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m)
    (p : ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m)) (hp : p ∈ utTerms Γ i σ) :
    ∃ t ∈ Γ.terms, ∃ j : Fin Γ.n,
      p.1 = t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l) := by
  unfold utTerms at hp
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
  exact ⟨t, (List.mem_filter.1 ht).1, j, rfl⟩

theorem utTerms_inner (Γ : EFG) (i : Fin Γ.n) (t : EFGTerm Γ.n Γ.T) :
    ((((List.finRange Γ.n).filter (fun j => j ≠ i)).map (fun j =>
      (t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l),
        (⟨j, t.seq j⟩ : Σ j : Fin Γ.n, Fin (Γ.T j).m)))).map (fun p => |p.1|)).sum ≤
      Γ.n * |t.pay i| := by
  rw [List.map_map]
  refine (lq_le_len _ _ (|t.pay i|) fun j _ => ?_).trans ?_
  · simp only [Function.comp, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (prodRef_abs Γ _ t)
  · have : (((List.finRange Γ.n).filter (fun j => j ≠ i)).length : ℚ) ≤ Γ.n := by
      have := List.length_filter_le (fun j => decide (j ≠ i)) (List.finRange Γ.n)
      rw [List.length_finRange] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

theorem U1_le (Γ : EFG) (i : Fin Γ.n) :
    ∑ σ, ((utTerms Γ i σ).map (fun p => |p.1|)).sum ≤ Γ.n * (Pn Γ : ℚ) := by
  have h1 : ∀ σ, ((utTerms Γ i σ).map (fun p => |p.1|)).sum ≤
      ((Γ.terms.filter (fun t => t.seq i = σ)).map (fun t => (Γ.n : ℚ) * |t.pay i|)).sum := by
    intro σ
    unfold utTerms
    rw [lq_flatMap]
    exact lq_sum_le _ _ _ fun t _ => utTerms_inner Γ i t
  refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
  rw [lq_fiber Γ.terms (fun t => t.seq i) (fun t => (Γ.n : ℚ) * |t.pay i|)]
  have e : (Γ.terms.map (fun t => (Γ.n : ℚ) * |t.pay i|)).sum =
      Γ.n * (Γ.terms.map (fun t => |t.pay i|)).sum := by
    rw [← List.sum_map_mul_left]
  rw [e]
  exact mul_le_mul_of_nonneg_left (pay_le_Pn Γ i) (Nat.cast_nonneg _)

theorem n_pos (Γ : EFG) (i : Fin Γ.n) : 1 ≤ Γ.n := by
  have := i.2; omega

theorem U0_le (Γ : EFG) (i : Fin Γ.n) :
    ∑ σ, |utConst Γ i σ| ≤ Γ.n * (Pn Γ : ℚ) := by
  have hn : |(Γ.n : ℚ) - 2| ≤ Γ.n := by
    have := n_pos Γ i
    rw [abs_le]; constructor
    · have : (1 : ℚ) ≤ Γ.n := by exact_mod_cast this
      linarith
    · linarith
  have h1 : ∀ σ, |utConst Γ i σ| ≤
      ((Γ.terms.filter (fun t => t.seq i = σ)).map (fun t => (Γ.n : ℚ) * |t.pay i|)).sum := by
    intro σ
    unfold utConst
    refine (lq_abs_sum _ _).trans (lq_sum_le _ _ _ fun t _ => ?_)
    rw [abs_mul, abs_mul, abs_neg]
    have := prodRef_abs Γ (Finset.univ.erase i) t
    have h0 : 0 ≤ |t.pay i| := abs_nonneg _
    calc |(Γ.n : ℚ) - 2| * |t.pay i| * |∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l)|
        ≤ |(Γ.n : ℚ) - 2| * |t.pay i| * 1 :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) h0)
      _ ≤ Γ.n * |t.pay i| := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hn h0
  refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
  rw [lq_fiber Γ.terms (fun t => t.seq i) (fun t => (Γ.n : ℚ) * |t.pay i|)]
  have e : (Γ.terms.map (fun t => (Γ.n : ℚ) * |t.pay i|)).sum =
      Γ.n * (Γ.terms.map (fun t => |t.pay i|)).sum := by
    rw [← List.sum_map_mul_left]
  rw [e]
  exact mul_le_mul_of_nonneg_left (pay_le_Pn Γ i) (Nat.cast_nonneg _)

def IV (Γ : EFG) (q : ℚ) : Prop := ∃ z : ℤ, q = z ∧ |z| ≤ 1 + Γ.dim

theorem ent_of_IV (Γ : EFG) (q : ℚ) (h : IV Γ q) : EntGood (Lg Γ) (Kg Γ) q := by
  obtain ⟨z, rfl, hz⟩ := h
  refine ⟨IsI.mul (IsI.int (Lg Γ)) (IsI.int z), ?_⟩
  rw [abs_mul, Nat.abs_cast]
  have hz' : |(z : ℚ)| ≤ 1 + Γ.dim := by
    have : |((z : ℤ) : ℚ)| = ((|z| : ℤ) : ℚ) := (Int.cast_abs).symm
    rw [this]; exact_mod_cast hz
  unfold Kg; push_cast
  have hP : (0 : ℚ) ≤ Γ.n * Pn Γ := by positivity
  calc (Lg Γ : ℚ) * |(z : ℚ)| ≤ Lg Γ * (1 + Γ.dim) :=
        mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg _)
    _ ≤ Lg Γ * (1 + Γ.dim + Γ.n * Pn Γ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem IV_zero (Γ : EFG) : IV Γ 0 := ⟨0, by simp, by rw [abs_zero]; omega⟩
theorem IV_one (Γ : EFG) : IV Γ 1 := ⟨1, by simp, by rw [abs_one]; omega⟩
theorem IV_neg (Γ : EFG) {q : ℚ} (h : IV Γ q) : IV Γ (-q) := by
  obtain ⟨z, rfl, hz⟩ := h; exact ⟨-z, by push_cast; ring, by rw [abs_neg]; exact hz⟩

theorem IV_unit (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) (c : Fin Γ.dim) :
    IV Γ (unitR Γ i σ c) := by
  unfold unitR
  split_ifs
  · exact IV_one Γ
  · exact IV_zero Γ

theorem IV_flow (Γ : EFG) (i : Fin Γ.n) (j : Fin (Γ.T i).k) (c : Fin Γ.dim) :
    IV Γ ((unitR Γ i ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, unitR Γ i a) c) := by
  have hint : ∀ a : Fin (Γ.T i).m, ∃ z : ℤ, unitR Γ i a c = z ∧ 0 ≤ z ∧ z ≤ 1 := by
    intro a; unfold unitR; split_ifs
    · exact ⟨1, by simp, by norm_num, le_rfl⟩
    · exact ⟨0, by simp, le_rfl, by norm_num⟩
  choose zf hzf h0 h1 using hint
  refine ⟨zf ((Γ.T i).parent j) - ∑ a ∈ (Γ.T i).acts j, zf a, ?_, ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_apply]
    push_cast
    rw [hzf]
    congr 1
    exact Finset.sum_congr rfl fun a _ => hzf a
  · have hs0 : 0 ≤ ∑ a ∈ (Γ.T i).acts j, zf a := Finset.sum_nonneg fun a _ => h0 a
    have hs1 : ∑ a ∈ (Γ.T i).acts j, zf a ≤ ((Γ.T i).acts j).card := by
      have := Finset.sum_le_sum (s := (Γ.T i).acts j) (fun a _ => h1 a)
      simpa using this
    have hc : ((Γ.T i).acts j).card ≤ (Γ.T i).m := by
      have := Finset.card_le_univ ((Γ.T i).acts j); simpa using this
    have hm := m_le_dim Γ i
    have hc' : (((Γ.T i).acts j).card : ℤ) ≤ Γ.dim := by exact_mod_cast hc.trans hm
    have := h0 ((Γ.T i).parent j); have := h1 ((Γ.T i).parent j)
    rw [abs_le]; constructor <;> push_cast <;> linarith

theorem good_IV (Γ : EFG) (r : RowT Γ) (h1 : ∀ c, IV Γ (r.1 c)) (h2 : ∀ c, IV Γ (r.2.1 c))
    (h3 : IV Γ r.2.2.1) (h4 : IV Γ r.2.2.2.1) : RowGood Γ (Lg Γ) (Kg Γ) r :=
  ⟨fun c => ent_of_IV Γ _ (h1 c), fun c => ent_of_IV Γ _ (h2 c), ent_of_IV Γ _ h3,
    ent_of_IV Γ _ h4⟩

theorem good_zero (Γ : EFG) : RowGood Γ (Lg Γ) (Kg Γ) (zeroRow Γ) :=
  good_IV Γ _ (fun _ => IV_zero Γ) (fun _ => IV_zero Γ) (IV_zero Γ) (IV_zero Γ)

theorem good_floor (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    RowGood Γ (Lg Γ) (Kg Γ) (-unitR Γ i σ, 0, 0, -(1 / 2) ^ (Γ.T i).m, (Γ.T i).m) := by
  refine ⟨fun c => ent_of_IV Γ _ (IV_neg Γ (IV_unit Γ i σ c)), fun c => ent_of_IV Γ _ (IV_zero Γ),
    ent_of_IV Γ _ (IV_zero Γ), ?_⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (m_le_dim Γ i)
  have hval : (Lg Γ : ℚ) * (-(1 / 2) ^ (Γ.T i).m) = ((-(Dg Γ * 2 ^ e : ℕ) : ℤ) : ℚ) := by
    unfold Lg; rw [he]; push_cast
    rw [pow_add, neg_mul_eq_mul_neg, div_pow, one_pow]
    field_simp
  refine ⟨⟨_, hval⟩, ?_⟩
  rw [abs_mul, Nat.abs_cast, abs_neg, abs_pow, abs_div, abs_one, abs_two]
  have h1 : ((1 : ℚ) / 2) ^ (Γ.T i).m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (Lg Γ : ℚ) ≤ Kg Γ := by
    unfold Kg; push_cast
    have : (1 : ℚ) ≤ 1 + Γ.dim + Γ.n * Pn Γ := by
      have : (0 : ℚ) ≤ Γ.dim + Γ.n * Pn Γ := by positivity
      linarith
    nlinarith [(Nat.cast_nonneg (Lg Γ) : (0 : ℚ) ≤ Lg Γ)]
  calc (Lg Γ : ℚ) * ((1 : ℚ) / 2) ^ (Γ.T i).m ≤ Lg Γ * 1 :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ Kg Γ := by rw [mul_one]; exact h2

theorem good_ut (Γ : EFG) (i : Fin Γ.n) (v : Fin (Γ.T i).m → ℚ)
    (hv : ∀ τ, ∃ z : ℤ, v τ = z ∧ |z| ≤ 1) : RowGood Γ (Lg Γ) (Kg Γ) (utRow Γ i v) := by
  choose zv hzv hzb using hv
  have hvabs : ∀ τ, |v τ| ≤ 1 := fun τ => by
    rw [hzv]; have : |((zv τ : ℤ) : ℚ)| = ((|zv τ| : ℤ) : ℚ) := (Int.cast_abs).symm
    rw [this]; exact_mod_cast hzb τ
  have hK : (Lg Γ : ℚ) * (Γ.n * Pn Γ) ≤ Kg Γ := by
    unfold Kg; push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have : (0 : ℚ) ≤ Γ.dim := Nat.cast_nonneg _
    linarith
  refine ⟨fun c => ⟨?_, ?_⟩, fun c => ent_of_IV Γ _ (IV_zero Γ), ⟨?_, ?_⟩, ent_of_IV Γ _ (IV_zero Γ)⟩
  · show IsI ((Lg Γ : ℚ) * ∑ σ, v σ * (((utTerms Γ i σ).filter _).map Prod.fst).sum)
    rw [Finset.mul_sum]
    refine IsI.fsum _ _ fun σ _ => ?_
    rw [mul_left_comm, ← List.sum_map_mul_left]
    refine IsI.mul (by rw [hzv]; exact IsI.int _) ?_
    refine IsI.lsum _ _ fun p hp => ?_
    obtain ⟨t, ht, j, hpe⟩ := utTerms_mem Γ i σ p (List.mem_filter.1 hp).1
    rw [hpe, ← mul_assoc]
    exact (pay_int Γ t ht i).mul (prodRef_int Γ _ t)
  · show |(Lg Γ : ℚ) * ∑ σ, v σ * (((utTerms Γ i σ).filter _).map Prod.fst).sum| ≤ Kg Γ
    rw [abs_mul, Nat.abs_cast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hK
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => ?_).trans (U1_le Γ i))
    rw [abs_mul]
    have h1 := (lq_abs_sum (((utTerms Γ i σ).filter
      (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ)))) Prod.fst)
    have h2 := lq_filter_le (utTerms Γ i σ) (fun p => decide (Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ)))
      (fun p => |p.1|) (fun _ _ => abs_nonneg _)
    have h3 := hvabs σ
    have h4 : 0 ≤ ((utTerms Γ i σ).map (fun p => |p.1|)).sum := lq_nonneg _ _ fun _ _ => abs_nonneg _
    calc |v σ| * |(((utTerms Γ i σ).filter
          (fun p => Γ.off p.2.1 + (p.2.2 : ℕ) = (c : ℕ))).map Prod.fst).sum|
        ≤ 1 * ((utTerms Γ i σ).map (fun p => |p.1|)).sum :=
          mul_le_mul h3 (h1.trans h2) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · show IsI ((Lg Γ : ℚ) * -∑ σ, v σ * utConst Γ i σ)
    rw [mul_neg, Finset.mul_sum]
    refine IsI.neg (IsI.fsum _ _ fun σ _ => ?_)
    rw [mul_left_comm]
    refine IsI.mul (by rw [hzv]; exact IsI.int _) ?_
    unfold utConst
    rw [← List.sum_map_mul_left]
    refine IsI.lsum _ _ fun t ht => ?_
    have ht' := (List.mem_filter.1 ht).1
    have e : (Lg Γ : ℚ) * (-((Γ.n : ℚ) - 2) * t.pay i *
        ∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l)) =
        (-((Γ.n : ℤ) - 2) : ℤ) * ((Lg Γ : ℚ) * t.pay i) *
          ∏ l ∈ Finset.univ.erase i, refStrat (Γ.T l) (t.seq l) := by push_cast; ring
    rw [e]
    exact ((IsI.int _).mul (pay_int Γ t ht' i)).mul (prodRef_int Γ _ t)
  · show |(Lg Γ : ℚ) * -∑ σ, v σ * utConst Γ i σ| ≤ Kg Γ
    rw [abs_mul, abs_neg, Nat.abs_cast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hK
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => ?_).trans (U0_le Γ i))
    rw [abs_mul]
    calc |v σ| * |utConst Γ i σ| ≤ 1 * |utConst Γ i σ| :=
          mul_le_mul_of_nonneg_right (hvabs σ) (abs_nonneg _)
      _ = _ := one_mul _

theorem frz_diff (T : TFDP) (b : Fin T.k → Fin T.m) (σ σ' : Fin T.m) :
    ∀ τ, ∃ z : ℤ, (frz T b σ - frz T b σ') τ = z ∧ |z| ≤ 1 := by
  intro τ
  simp only [Pi.sub_apply, frz]
  rcases pureOf_01 T (pathChoice T b σ) τ with h | h <;>
  rcases pureOf_01 T (pathChoice T b σ') τ with h' | h' <;> rw [h, h']
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨0, by simp, by simp⟩

theorem rows_good (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) :
    ∀ r ∈ extRowsT Γ xq, RowGood Γ (Lg Γ) (Kg Γ) r := by
  intro r hr
  obtain ⟨i, -, hr⟩ := List.mem_flatMap.1 hr
  dsimp only [playerRows] at hr
  simp only [List.mem_append] at hr
  rcases hr with (((hr | hr) | hr) | hr) | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact good_IV Γ _ (IV_unit Γ i _) (fun _ => IV_zero Γ) (IV_one Γ) (IV_zero Γ)
    · exact good_IV Γ _ (fun c => IV_neg Γ (IV_unit Γ i _ c)) (fun _ => IV_zero Γ)
        (IV_neg Γ (IV_one Γ)) (IV_zero Γ)
  · obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact good_IV Γ _ (IV_flow Γ i j) (fun _ => IV_zero Γ) (IV_zero Γ) (IV_zero Γ)
    · exact good_IV Γ _ (fun c => IV_neg Γ (IV_flow Γ i j c)) (fun _ => IV_zero Γ)
        (IV_zero Γ) (IV_zero Γ)
  · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hr
    exact good_floor Γ i σ
  · obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hr
    split
    · exact good_zero Γ
    · exact good_ut Γ i _ (frz_diff _ _ _ _)
  · obtain ⟨σ, -, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨σ', -, hr⟩ := List.mem_flatMap.1 hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · split_ifs
      · exact good_ut Γ i _ (frz_diff _ _ _ _)
      · exact good_zero Γ
    · split_ifs
      · exact good_ut Γ i _ (frz_diff _ _ _ _)
      · exact good_zero Γ
    · split_ifs
      · exact good_IV Γ _ (IV_unit Γ i σ) (fun c => IV_neg Γ (IV_unit Γ i σ' c)) (IV_zero Γ)
          (IV_zero Γ)
      · exact good_zero Γ

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext PPADRed.K2

theorem encList_len {α : Type} (e : α → List Bool) (l : List α) :
    (encList e l).length = (l.map (fun a => 1 + (e a).length)).sum + 1 := by
  unfold encList
  rw [List.length_append, List.length_flatMap]
  simp [Nat.add_comm]

theorem encList_ge {α : Type} (e : α → List Bool) (l : List α) :
    l.length + (l.map (fun a => (e a).length)).sum ≤ (encList e l).length := by
  rw [encList_len]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem encNat_len (n : ℕ) : (encNat n).length = 2 * n.size + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap, ← Nat.size_eq_bits_len]
  simp
  ring

theorem tfdp_enc_ge (T : TFDP) : T.m + T.k ≤ T.enc.length := by
  unfold TFDP.enc
  simp only [List.length_append]
  have h1 := encList_ge encNat (List.ofFn fun j => (T.parent j : ℕ))
  have h2 := encList_ge encOptNat (List.ofFn fun σ => (T.dec σ).map (fun j : Fin T.k => (j : ℕ)))
  simp only [List.length_ofFn] at h1 h2
  omega

theorem sum_ofFn_map {m : ℕ} {β : Type} (f : Fin m → β) (g : β → ℕ) :
    ((List.ofFn f).map g).sum = ∑ i, g (f i) := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem efg_n_tfdp (Γ : EFG) : Γ.n + ∑ i, ((Γ.T i).m + (Γ.T i).k) ≤ Γ.enc.length := by
  unfold EFG.enc
  simp only [List.length_append]
  have h1 := encList_ge id (List.ofFn fun i => (Γ.T i).enc)
  rw [sum_ofFn_map, List.length_ofFn] at h1
  have h2 : ∑ i, ((Γ.T i).m + (Γ.T i).k) ≤ ∑ i, (id (Γ.T i).enc).length :=
    Finset.sum_le_sum fun i _ => tfdp_enc_ge (Γ.T i)
  omega

theorem efg_n_le (Γ : EFG) : Γ.n ≤ Γ.enc.length := by have := efg_n_tfdp Γ; omega

theorem efg_dim_le (Γ : EFG) : Γ.dim + ∑ i, (Γ.T i).k ≤ Γ.enc.length := by
  have := efg_n_tfdp Γ
  unfold EFG.dim
  rw [← Finset.sum_add_distrib]
  omega

theorem enc_pos (Γ : EFG) : 1 ≤ Γ.enc.length := by
  unfold EFG.enc
  simp only [List.length_append, encNat_len]
  omega

theorem rat_code (q : ℚ) : q.den * (1 + q.num.natAbs) ≤ 2 ^ (encRat q).length := by
  unfold encRat encInt
  simp only [List.length_append, List.length_cons, encNat_len]
  have h1 : q.den ≤ 2 ^ q.den.size := (Nat.lt_size_self _).le
  have h2 : 1 + q.num.natAbs ≤ 2 ^ q.num.natAbs.size := by have := Nat.lt_size_self q.num.natAbs; omega
  calc q.den * (1 + q.num.natAbs) ≤ 2 ^ q.den.size * 2 ^ q.num.natAbs.size := Nat.mul_le_mul h1 h2
    _ = 2 ^ (q.den.size + q.num.natAbs.size) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem one_add_sum_le_prod {ι : Type} (s : Finset ι) (a : ι → ℕ) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    nlinarith [Nat.zero_le (a x), Nat.zero_le (∑ i ∈ s, a i)]

theorem one_add_lsum_le {α : Type} (l : List α) (a g : α → ℕ) (h : ∀ x ∈ l, 1 + a x ≤ g x) :
    1 + (l.map a).sum ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    nlinarith [Nat.zero_le (a x), Nat.zero_le ((l.map a).sum)]

theorem lprod_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem lprod_pow {α : Type} (l : List α) (E : α → ℕ) :
    (l.map (fun x => 2 ^ E x)).prod = 2 ^ (l.map E).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

def Ft (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : ℕ := ∏ i, ((t.pay i).den * (1 + (t.pay i).num.natAbs))

def Et (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : ℕ := ∑ i, (encRat (t.pay i)).length

theorem Ft_le (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : Ft Γ t ≤ 2 ^ Et Γ t := by
  unfold Ft Et
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun i _ => rat_code _

theorem Et_sum_le (Γ : EFG) : (Γ.terms.map (Et Γ)).sum ≤ Γ.enc.length := by
  unfold EFG.enc
  simp only [List.length_append]
  have h := encList_ge (fun t : EFGTerm Γ.n Γ.T =>
      encRatVec t.pay ++ encList encNat (List.ofFn fun i => (t.seq i : ℕ))) Γ.terms
  have h2 : (Γ.terms.map (Et Γ)).sum ≤ (Γ.terms.map (fun t => (encRatVec t.pay ++
      encList encNat (List.ofFn fun i => (t.seq i : ℕ))).length)).sum := by
    apply List.sum_le_sum
    intro t _
    rw [List.length_append]
    have h3 := encList_ge encRat (List.ofFn t.pay)
    rw [sum_ofFn_map] at h3
    unfold Et
    unfold encRatVec
    omega
  omega

theorem DP_le (Γ : EFG) : Dg Γ * (1 + Pn Γ) ≤ 2 ^ Γ.enc.length := by
  have hD : Dg Γ ≤ (Γ.terms.map (fun t => ∏ i, (t.pay i).den)).prod := le_rfl
  have hP : 1 + Pn Γ ≤ (Γ.terms.map (fun t => ∏ i, (1 + (t.pay i).num.natAbs))).prod := by
    unfold Pn
    apply one_add_lsum_le
    intro t _
    exact one_add_sum_le_prod _ _
  have e : (Γ.terms.map (fun t => ∏ i, (t.pay i).den)).prod *
      (Γ.terms.map (fun t => ∏ i, (1 + (t.pay i).num.natAbs))).prod =
      (Γ.terms.map (Ft Γ)).prod := by
    rw [← List.prod_map_mul]
    congr 1
    apply List.map_congr_left
    intro t _
    unfold Ft
    rw [Finset.prod_mul_distrib]
  calc Dg Γ * (1 + Pn Γ) ≤ (Γ.terms.map (fun t => ∏ i, (t.pay i).den)).prod *
        (Γ.terms.map (fun t => ∏ i, (1 + (t.pay i).num.natAbs))).prod := Nat.mul_le_mul hD hP
    _ = (Γ.terms.map (Ft Γ)).prod := e
    _ ≤ (Γ.terms.map (fun t => 2 ^ Et Γ t)).prod := lprod_le _ _ _ fun t _ => Ft_le Γ t
    _ = 2 ^ (Γ.terms.map (Et Γ)).sum := lprod_pow _ _
    _ ≤ 2 ^ Γ.enc.length := Nat.pow_le_pow_right (by norm_num) (Et_sum_le Γ)

theorem playerRows_len (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (i : Fin Γ.n) :
    (playerRows Γ xq i).length ≤ 2 + 2 * (Γ.T i).k + 2 * (Γ.T i).m + 3 * (Γ.T i).m ^ 2 := by
  simp [playerRows, List.length_flatMap]
  nlinarith

end K2A
end ProperEqExtensive
end

section
open Classical Polynomial Filter Topology

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext PPADRed.K2

theorem floor_to_seq (Γ : EFG) (ε : ℝ) (hε : 0 < ε) (x : Γ.Profile)
    (h : Γ.IsEpsSeqProperEqFloor ε x) : Γ.IsEpsSeqProperEq ε x := by
  intro i
  obtain ⟨h1, h2, h3⟩ := h i
  exact ⟨h1, fun σ => lt_of_lt_of_le (by positivity) (h2 σ), h3⟩

theorem ppadEps_pos (Γ : EFG) : (0 : ℝ) < (PPADRed.ppadEps Γ : ℝ) := by
  unfold PPADRed.ppadEps; push_cast; positivity

theorem ext_core (Γ : EFG) (hp : Γ.IsPolymatrix) (xq : ∀ j, Fin (Γ.T j).m → ℚ) (L K : ℕ)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hg : ∀ r ∈ extRowsT Γ xq, RowGood Γ L K r)
    (hQ : (Γ.dim + 1).factorial * (2 * K) * ((extRowsT Γ xq).length * (2 * K) ^ 2) ^ Γ.dim ≤
      qBound Γ)
    (ht : 16 * (qBound Γ : ℝ) ^ 4 * (PPADRed.ppadEps Γ : ℝ) < 1)
    (l : List ℚ) (hl : (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈
      Set.extremePoints ℝ (extPoly Γ xq (PPADRed.ppadEps Γ))) :
    Γ.IsNFProperEqPoint (Γ.ofRat (extOut Γ l)) := by
  obtain ⟨Q, hQe⟩ : ∃ Q, qBound Γ = Q := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [← hQe]; exact Nat.one_le_two_pow
  rw [hQe] at hQ ht
  set R := extRowsT Γ xq with hR
  set th : ℝ := (PPADRed.ppadEps Γ : ℝ) with hth
  have hth0 : 0 < th := ppadEps_pos Γ
  have hS : ∀ t : ℝ, rowsSet (ApL Γ L R) (bpL Γ L R) t = {x | ∀ r ∈ R, rowOK Γ t x r} :=
    rowsSet_eq Γ L K hL R hg
  have hE : extPoly Γ xq (PPADRed.ppadEps Γ) = rowsSet (ApL Γ L R) (bpL Γ L R) th := by
    rw [hS]; ext x; exact mem_extPoly Γ xq _ x
  rw [hE] at hl
  obtain ⟨w, hden, hclose, hseq⟩ := vertex_poly (ApL Γ L R) (bpL Γ L R) (2 * K) (by omega)
    (fun r c => l1_ApT Γ L K _ (hg _ (List.get_mem _ _)) c)
    (fun r => l1_bpT Γ L K _ (hg _ (List.get_mem _ _))) Q hQ1
    (by simpa [Fintype.card_fin] using hQ) th hth0 ht
    (fun t ht0 _ x hx c => by rw [hS] at hx; exact rows_bdd Γ xq t ht0 x hx c) _ hl
  have hout : Γ.ofRat (extOut Γ l) = profOf Γ (fun c => (w c : ℝ)) := by
    funext i σ
    show ((PPADRed.ratRound (l.getD (Γ.off i + σ) 0) (qBound Γ) : ℚ) : ℝ) = ((w (flat Γ ⟨i, σ⟩)) : ℝ)
    rw [hQe, PPADRed.ratRound_spec _ _ _ (hden _) (by have := hclose (flat Γ ⟨i, σ⟩); exact this)]
  rw [hout]
  clear_value th
  apply ((theorem_4_2).2 Γ _).1
  obtain ⟨εt, hεt⟩ : ∃ εt : ℕ → ℝ, εt = fun k : ℕ => th * (1 / ((k : ℝ) + 1)) := ⟨_, rfl⟩
  have hεpos : ∀ k, 0 < εt k := fun k => by
    rw [hεt]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by
      apply div_pos one_pos; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    exact mul_pos hth0 this
  have hεle : ∀ k, εt k ≤ th := fun k => by
    rw [hεt]
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    exact mul_le_of_le_one_right hth0.le h2
  have hεlim : Tendsto εt atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul th
    rw [mul_zero] at this; rw [hεt]; exact this
  have hy := fun k => hseq (εt k) (hεpos k) (hεle k)
  choose y hyS hyc using hy
  refine ⟨fun k => profOf Γ (y k), εt, hεpos, hεlim, ?_, fun k => ?_⟩
  · rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro σ
    simp only [profOf]
    set c := flat Γ ⟨i, σ⟩
    have hb : Tendsto (fun k => 4 * (Q : ℝ) ^ 2 * εt k) atTop (𝓝 0) := by
      have := hεlim.const_mul (4 * (Q : ℝ) ^ 2); rwa [mul_zero] at this
    have hlo : Tendsto (fun k => (w c : ℝ) - 4 * (Q : ℝ) ^ 2 * εt k) atTop (𝓝 (w c : ℝ)) := by
      have := (tendsto_const_nhds (x := (w c : ℝ))).sub hb; rwa [sub_zero] at this
    have hhi : Tendsto (fun k => (w c : ℝ) + 4 * (Q : ℝ) ^ 2 * εt k) atTop (𝓝 (w c : ℝ)) := by
      have := (tendsto_const_nhds (x := (w c : ℝ))).add hb; rwa [add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k => ?_) (fun k => ?_)
    · have := abs_le.1 (hyc k c); simp only; linarith [this.1]
    · have := abs_le.1 (hyc k c); simp only; linarith [this.2]
  · have hk := hyS k
    rw [hS] at hk
    exact floor_to_seq Γ _ (hεpos k) _ (rows_sound Γ hp xq _ (hεpos k) _ hk)

theorem unflat_zProf (Γ : EFG) (N : ℕ) (z : Fin N → ℚ) :
    Γ.unflat (Circuit.extend fun k => (z k : ℝ)) = Γ.ofRat (zProf Γ z) := by
  funext i σ
  simp only [EFG.unflat, Circuit.extend, EFG.ofRat, zProf]
  split_ifs <;> simp

theorem ext_math_of (Γ : EFG) (hp : Γ.IsPolymatrix) (N : ℕ) (z : Fin N → ℚ)
    (hz : Γ.IsEpsSeqProperEqFloor (PPADRed.ppadEps Γ)
      (Γ.unflat (Circuit.extend fun k => (z k : ℝ))))
    (hB : ∃ L K : ℕ, 1 ≤ L ∧ 1 ≤ K ∧ (∀ r ∈ extRowsT Γ (zProf Γ z), RowGood Γ L K r) ∧
      (Γ.dim + 1).factorial * (2 * K) * ((extRowsT Γ (zProf Γ z)).length * (2 * K) ^ 2) ^ Γ.dim ≤
        qBound Γ)
    (ht : 16 * (qBound Γ : ℝ) ^ 4 * (PPADRed.ppadEps Γ : ℝ) < 1) :
    (extPoly Γ (zProf Γ z) (PPADRed.ppadEps Γ)).Nonempty ∧
    (∃ B : ℝ, ∀ x ∈ extPoly Γ (zProf Γ z) (PPADRed.ppadEps Γ), ∀ c, |x c| ≤ B) ∧
    ∀ l : List ℚ, (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈
      Set.extremePoints ℝ (extPoly Γ (zProf Γ z) (PPADRed.ppadEps Γ)) →
      Γ.IsNFProperEqPoint (Γ.ofRat (extOut Γ l)) := by
  rw [unflat_zProf] at hz
  obtain ⟨L, K, hL, hK, hg, hQ⟩ := hB
  refine ⟨⟨_, rows_complete Γ hp _ _ hz⟩, ⟨1, fun x hx c => ?_⟩,
    fun l hl => ext_core Γ hp _ L K hL hK hg hQ ht l hl⟩
  rw [mem_extPoly] at hx
  exact rows_bdd Γ _ _ (ppadEps_pos Γ) x hx c

end K2A
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace K2A
open K2L PPADRed.Ext PPADRed.K2

theorem rowsT_len (Γ : EFG) (xq : ∀ j, Fin (Γ.T j).m → ℚ) :
    (extRowsT Γ xq).length ≤ 2 ^ (2 * Γ.enc.length + 3) := by
  set s := Γ.enc.length
  have h1 : (extRowsT Γ xq).length = ∑ i, (playerRows Γ xq i).length := by
    unfold extRowsT
    rw [List.length_flatMap, Fin.sum_univ_def]
  have h2 : ∑ i, (playerRows Γ xq i).length ≤
      ∑ i, (2 + 2 * (Γ.T i).k + 2 * (Γ.T i).m + 3 * ((Γ.T i).m * Γ.dim)) := by
    refine Finset.sum_le_sum fun i _ => (playerRows_len Γ xq i).trans ?_
    have := m_le_dim Γ i
    have : (Γ.T i).m ^ 2 ≤ (Γ.T i).m * Γ.dim := by rw [sq]; exact Nat.mul_le_mul_left _ this
    omega
  have h3 : ∑ i, (2 + 2 * (Γ.T i).k + 2 * (Γ.T i).m + 3 * ((Γ.T i).m * Γ.dim)) =
      2 * Γ.n + 2 * ∑ i, (Γ.T i).k + 2 * Γ.dim + 3 * (Γ.dim * Γ.dim) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    unfold EFG.dim; ring
  have h4 := efg_n_tfdp Γ
  have h5 := efg_dim_le Γ
  have hd : Γ.dim ≤ s := by omega
  have hdd : Γ.dim * Γ.dim ≤ s * s := Nat.mul_le_mul hd hd
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have hss : s * s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hs.le hs.le
  have hsum : Γ.n + ∑ i, (Γ.T i).k + Γ.dim ≤ s := by
    unfold EFG.dim; rw [Finset.sum_add_distrib] at h4; omega
  have e : 2 ^ (2 * s + 3) = 8 * (2 ^ s * 2 ^ s) := by ring
  rw [h1, e]
  have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  nlinarith

theorem Kg_le (Γ : EFG) : 2 * Kg Γ ≤ 2 ^ (3 * Γ.enc.length + 1) := by
  set s := Γ.enc.length
  have hd : Γ.dim ≤ s := by have := efg_dim_le Γ; omega
  have hn : Γ.n ≤ s := efg_n_le Γ
  have hDP := DP_le Γ
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have hA : 1 + Γ.dim + Γ.n * Pn Γ ≤ (1 + s) * (1 + Pn Γ) := by nlinarith
  have hB : Dg Γ * (1 + Γ.dim + Γ.n * Pn Γ) ≤ 2 ^ s * 2 ^ s := by
    calc Dg Γ * (1 + Γ.dim + Γ.n * Pn Γ) ≤ Dg Γ * ((1 + s) * (1 + Pn Γ)) := Nat.mul_le_mul_left _ hA
      _ = (1 + s) * (Dg Γ * (1 + Pn Γ)) := by ring
      _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul (by omega) hDP
  have hC : 2 ^ Γ.dim ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hd
  unfold Kg Lg
  calc 2 * (Dg Γ * 2 ^ Γ.dim * (1 + Γ.dim + Γ.n * Pn Γ)) =
        2 * 2 ^ Γ.dim * (Dg Γ * (1 + Γ.dim + Γ.n * Pn Γ)) := by ring
    _ ≤ 2 * 2 ^ s * (2 ^ s * 2 ^ s) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) hB
    _ = 2 ^ (3 * s + 1) := by ring

theorem hb_bound (s d R K : ℕ) (hd : d ≤ s) (hR : R ≤ 2 ^ (2 * s + 3)) (hK : 2 * K ≤ 2 ^ (3 * s + 1)) :
    (d + 1).factorial * (2 * K) * (R * (2 * K) ^ 2) ^ d ≤ 2 ^ ((s + 10) ^ 3) := by
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have hF : (d + 1).factorial ≤ 2 ^ (s * (s + 1)) :=
    calc (d + 1).factorial ≤ (s + 1).factorial := Nat.factorial_le (by omega)
      _ ≤ (s + 1) ^ (s + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ s) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (s * (s + 1)) := by rw [← pow_mul]
  have hX : R * (2 * K) ^ 2 ≤ 2 ^ (8 * s + 5) :=
    calc R * (2 * K) ^ 2 ≤ 2 ^ (2 * s + 3) * (2 ^ (3 * s + 1)) ^ 2 :=
          Nat.mul_le_mul hR (Nat.pow_le_pow_left hK 2)
      _ = 2 ^ (8 * s + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hY : (R * (2 * K) ^ 2) ^ d ≤ 2 ^ ((8 * s + 5) * s) :=
    calc (R * (2 * K) ^ 2) ^ d ≤ (2 ^ (8 * s + 5)) ^ d := Nat.pow_le_pow_left hX d
      _ ≤ (2 ^ (8 * s + 5)) ^ s := Nat.pow_le_pow_right Nat.one_le_two_pow hd
      _ = 2 ^ ((8 * s + 5) * s) := by rw [← pow_mul]
  calc (d + 1).factorial * (2 * K) * (R * (2 * K) ^ 2) ^ d
      ≤ 2 ^ (s * (s + 1)) * 2 ^ (3 * s + 1) * 2 ^ ((8 * s + 5) * s) :=
        Nat.mul_le_mul (Nat.mul_le_mul hF hK) hY
    _ = 2 ^ (s * (s + 1) + (3 * s + 1) + (8 * s + 5) * s) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ ((s + 10) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by
        have e1 : s * (s + 1) + (3 * s + 1) + (8 * s + 5) * s = 9 * (s * s) + 9 * s + 1 := by ring
        have e2 : (s + 10) ^ 3 = s * s * s + 30 * (s * s) + 300 * s + 1000 := by ring
        rw [e1, e2]; nlinarith [Nat.zero_le (s * s * s), Nat.zero_le (s * s)])

theorem eps_bound (Γ : EFG) : 16 * (qBound Γ : ℝ) ^ 4 * (PPADRed.ppadEps Γ : ℝ) < 1 := by
  obtain ⟨a, ha⟩ : ∃ a, (Γ.enc.length + 10) ^ 3 = a := ⟨_, rfl⟩
  have ha1 : 1000 ≤ a := by
    rw [← ha]
    have := Nat.pow_le_pow_left (show 10 ≤ Γ.enc.length + 10 by omega) 3
    norm_num at this; exact this
  have e6 : (Γ.enc.length + 10) ^ 6 = a * a := by rw [← ha]; ring
  unfold qBound PPADRed.ppadEps
  rw [ha, e6]
  push_cast
  have hlt : 4 + 4 * a < a * a := by nlinarith
  have h2 : (2 : ℝ) ^ (4 + 4 * a) < 2 ^ (a * a) := pow_lt_pow_right₀ (by norm_num) hlt
  have e : (16 : ℝ) * ((2 : ℝ) ^ a) ^ 4 = 2 ^ (4 + 4 * a) := by
    rw [pow_add, ← pow_mul]; norm_num; ring
  rw [e, mul_one_div, div_lt_one (by positivity)]
  exact h2

theorem ext_math_K2 (Γ : EFG) (hp : Γ.IsPolymatrix) (N : ℕ) (z : Fin N → ℚ)
    (hz : Γ.IsEpsSeqProperEqFloor (PPADRed.ppadEps Γ)
      (Γ.unflat (Circuit.extend fun k => (z k : ℝ)))) :
    (extPoly Γ (zProf Γ z) (PPADRed.ppadEps Γ)).Nonempty ∧
    (∃ B : ℝ, ∀ x ∈ extPoly Γ (zProf Γ z) (PPADRed.ppadEps Γ), ∀ c, |x c| ≤ B) ∧
    ∀ l : List ℚ, (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈
      Set.extremePoints ℝ (extPoly Γ (zProf Γ z) (PPADRed.ppadEps Γ)) →
      Γ.IsNFProperEqPoint (Γ.ofRat (extOut Γ l)) := by
  refine ext_math_of Γ hp N z hz ⟨Lg Γ, Kg Γ, Lg_pos Γ, Kg_pos Γ, rows_good Γ _, ?_⟩ (eps_bound Γ)
  have hd : Γ.dim ≤ Γ.enc.length := by have := efg_dim_le Γ; omega
  exact hb_bound _ _ _ _ hd (rowsT_len Γ _) (Kg_le Γ)

end K2A
end ProperEqExtensive
end

open ProperEqExtensive ProperEqExtensive.PPADRed in
theorem solution (Γ : EFG) (hp : Γ.IsPolymatrix) (N : ℕ) (z : Fin N → ℚ) (hz : Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend fun k => (z k : ℝ)))) : (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)).Nonempty ∧ (∃ B : ℝ, ∀ x ∈ Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ), ∀ c, |x c| ≤ B) ∧ ∀ l : List ℚ, (fun c : Fin Γ.dim => ((l.getD c 0 : ℚ) : ℝ)) ∈ Set.extremePoints ℝ (Ext.extPoly Γ (Ext.zProf Γ z) (ppadEps Γ)) → Γ.IsNFProperEqPoint (Γ.ofRat (Ext.extOut Γ l)) :=
  ProperEqExtensive.K2A.ext_math_K2 Γ hp N z hz
