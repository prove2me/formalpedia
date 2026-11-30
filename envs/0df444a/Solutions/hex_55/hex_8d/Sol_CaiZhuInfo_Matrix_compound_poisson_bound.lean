-- Prove2me | solution 1 for CaiZhuInfo.Matrix.compound_poisson_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:27:07.918353+00:00
-- url     : https://prove2.me/submissions/c11a41fd-0f89-483a-b9bf-62cf2c00e8c2

import Mathlib
import Theorems.hex_a2.hex_be.Thm_CaiZhuInfo_Matrix_threshold_sum_bound
import Theorems.hex_34.hex_e5.Thm_CaiZhuInfo_Matrix_layer_decomposition
import Theorems.hex_76.hex_4d.Thm_CaiZhuInfo_Matrix_layer_scale_entropy
import Definitions.hex_6d.hex_73.Def_CaiZhuInfo_Matrix_compoundPoissonPoint

open MeasureTheory
open scoped Classical ENNReal
open CaiZhuInfo.Matrix

namespace CZ_CP
variable {G : Type}

noncomputable def sEquiv (Q : PMF G) (hQ : Q.support.Finite) :
    Fin hQ.toFinset.card ≃ hQ.toFinset := hQ.toFinset.equivFin.symm

noncomputable def sortPerm (Q : PMF G) (hQ : Q.support.Finite) :
    Equiv.Perm (Fin hQ.toFinset.card) :=
  Tuple.sort (fun i => OrderDual.toDual (Q (sEquiv Q hQ i)))

noncomputable def pt (Q : PMF G) (hQ : Q.support.Finite) (i : Fin hQ.toFinset.card) : G :=
  (sEquiv Q hQ (sortPerm Q hQ i) : G)

theorem pt_injective (Q : PMF G) (hQ : Q.support.Finite) : Function.Injective (pt Q hQ) := by
  intro i j h
  unfold pt at h
  have := Subtype.val_injective h
  exact (sortPerm Q hQ).injective ((sEquiv Q hQ).injective this)

theorem pt_covers (Q : PMF G) (hQ : Q.support.Finite) (g : G) :
    Q g ≠ 0 ↔ ∃ i, pt Q hQ i = g := by
  constructor
  · intro hg
    have hm : g ∈ hQ.toFinset := by simpa [Set.Finite.mem_toFinset] using hg
    refine ⟨(sortPerm Q hQ).symm ((sEquiv Q hQ).symm ⟨g, hm⟩), ?_⟩
    simp [pt]
  · rintro ⟨i, rfl⟩
    have hm := (sEquiv Q hQ (sortPerm Q hQ i)).2
    rw [Set.Finite.mem_toFinset] at hm
    exact (PMF.mem_support_iff _ _).1 hm

theorem pt_decreasing (Q : PMF G) (hQ : Q.support.Finite) (i j : Fin hQ.toFinset.card)
    (hij : i ≤ j) : Q (pt Q hQ j) ≤ Q (pt Q hQ i) := by
  have := Tuple.monotone_sort (fun i => OrderDual.toDual (Q (sEquiv Q hQ i))) hij
  exact this

noncomputable def mkLayer (Q : PMF G) (hQ : Q.support.Finite) : LayerData G where
  Q := Q
  length := hQ.toFinset.card
  point := pt Q hQ
  injective := pt_injective Q hQ
  covers := pt_covers Q hQ
  decreasing := pt_decreasing Q hQ


section Layer
variable (L : LayerData G)

theorem card_layer (i : Fin L.length) : (L.layer i).card = i.val + 1 := by
  unfold LayerData.layer
  rw [Finset.card_image_of_injective _ L.injective]
  have : (Finset.univ.filter fun j : Fin L.length => j ≤ i) = Finset.Iic i := by
    ext j; simp
  rw [this, Fin.card_Iic]

theorem layer_nonempty (i : Fin L.length) : (L.layer i).Nonempty := by
  rw [← Finset.card_pos, card_layer]; omega

noncomputable def U (i : Fin L.length) : PMF G :=
  PMF.uniformOfFinset (L.layer i) (layer_nonempty L i)

theorem U_apply (i : Fin L.length) (g : G) :
    U L i g = if g ∈ L.layer i then ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  unfold U
  rw [PMF.uniformOfFinset_apply, card_layer]

theorem U_le (i : Fin L.length) (g : G) : U L i g ≤ ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [U_apply]; split_ifs <;> simp

theorem U_toReal (i : Fin L.length) (g : G) : (U L i g).toReal = L.layerMass i g := by
  rw [U_apply]; unfold LayerData.layerMass
  split_ifs
  · rw [ENNReal.toReal_inv]
    congr 1
    rw [ENNReal.toReal_natCast]; push_cast; ring
  · simp

variable [Group G]

noncomputable def Wt : PMF (Fin L.length) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (L.weight i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (layer_decomposition L).1 i),
      (layer_decomposition L).2.1, ENNReal.ofReal_one])

theorem Wt_apply (i : Fin L.length) : Wt L i = ENNReal.ofReal (L.weight i) := rfl

theorem Q_eq_bind : L.Q = (Wt L).bind (U L) := by
  ext g
  rw [PMF.bind_apply, tsum_fintype]
  have h1 : L.Q g = ENNReal.ofReal (mass L.Q g) := by
    unfold mass; rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [h1, (layer_decomposition L).2.2 g, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul ((layer_decomposition L).1 i), Wt_apply, ← U_toReal,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · intro i _
    refine mul_nonneg ((layer_decomposition L).1 i) ?_
    rw [← U_toReal]; exact ENNReal.toReal_nonneg

end Layer

section Joint
variable [Group G] (L : LayerData G)

def ell (i : Fin L.length) : ℕ := Nat.log2 (i.val + 1)

noncomputable def step (p : G × ℕ) : PMF (G × ℕ) :=
  (Wt L).bind (fun i => (U L i).map (fun x => (p.1 * x, max p.2 (ell L i))))

noncomputable def T : ℕ → PMF (G × ℕ)
  | 0 => PMF.pure (1, 0)
  | k + 1 => (T k).bind (step L)

theorem T_fst (k : ℕ) : (T L k).map Prod.fst = convolutionPower L.Q k := by
  induction k with
  | zero => simp [T, convolutionPower, PMF.pure_map]
  | succ k ih =>
    rw [T, convolutionPower, CaiZhuInfo.Matrix.convolution, PMF.map_bind, ← ih, PMF.bind_map]
    congr 1
    funext p
    simp only [Function.comp, step, PMF.map_bind, PMF.map_comp]
    rw [Q_eq_bind L, PMF.map_bind]
    rfl

theorem map_apply' (V : PMF G) (a b : G) (c d : ℕ) :
    (V.map (fun x => (a * x, c))) (b, d) = if d = c then V (a⁻¹ * b) else 0 := by
  rw [PMF.map_apply]
  rw [tsum_eq_single (a⁻¹ * b)]
  · by_cases h : d = c
    · simp [h]
    · simp [h]
  · intro x hx
    rw [if_neg]
    intro h
    apply hx
    have h1 : b = a * x := (Prod.ext_iff.1 h).1
    rw [h1, inv_mul_cancel_left]

theorem swap3 {α β γ : Type} (f : α → β → γ → ℝ≥0∞) :
    ∑' a, ∑' b, ∑' c, f a b c = ∑' c, ∑' b, ∑' a, f a b c := by
  have h1 : ∀ a, ∑' b, ∑' c, f a b c = ∑' c, ∑' b, f a b c := fun a => ENNReal.tsum_comm
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  congr 1; funext c
  exact ENNReal.tsum_comm

theorem T_succ_apply (k : ℕ) (g' : G) (m' : ℕ) :
    T L (k + 1) (g', m') = ∑' i, Wt L i * ∑' m,
      (if m' = max m (ell L i) then ∑' g, T L k (g, m) * U L i (g⁻¹ * g') else 0) := by
  rw [T, PMF.bind_apply]
  simp only [step, PMF.bind_apply, map_apply']
  rw [ENNReal.tsum_prod' (α := G) (β := ℕ)]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [swap3]
  congr 1; funext i
  congr 1; funext m
  split_ifs with h
  · rw [← ENNReal.tsum_mul_left]
    congr 1; funext g
    ring
  · simp

noncomputable def S (k m : ℕ) : ℝ≥0∞ := ∑' g, T L k (g, m)

theorem sum_U_left (i : Fin L.length) (g' : G) : ∑' g, U L i (g⁻¹ * g') = 1 := by
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft g')
  rw [← Equiv.tsum_eq e]
  have : ∀ y, U L i ((e y)⁻¹ * g') = U L i y := by
    intro y; congr 1; simp [e, mul_assoc]
  simp_rw [this]
  exact PMF.tsum_coe _

theorem sum_U_right (i : Fin L.length) (g : G) : ∑' g', U L i (g⁻¹ * g') = 1 := by
  rw [← Equiv.tsum_eq (Equiv.mulLeft g)]
  have : ∀ y, U L i (g⁻¹ * (Equiv.mulLeft g y)) = U L i y := by
    intro y; congr 1; simp
  simp_rw [this]
  exact PMF.tsum_coe _

theorem tsum_ite_const {α : Type} (c : Prop) [Decidable c] (f : α → ℝ≥0∞) :
    (∑' x, if c then f x else 0) = if c then ∑' x, f x else 0 := by
  split_ifs <;> simp

theorem S_zero (m : ℕ) : S L 0 m = if m = 0 then 1 else 0 := by
  unfold S
  simp only [T, PMF.pure_apply]
  rw [tsum_eq_single 1]
  · by_cases h : m = 0 <;> simp [h, Prod.ext_iff]
  · intro g hg; simp [Prod.ext_iff, hg]

theorem S_succ (k m' : ℕ) : S L (k + 1) m' =
    ∑' i, Wt L i * ∑' m, (if m' = max m (ell L i) then S L k m else 0) := by
  unfold S
  simp_rw [T_succ_apply]
  rw [ENNReal.tsum_comm]
  congr 1; funext i
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  congr 1; funext m
  rw [tsum_ite_const]
  split_ifs
  · rw [ENNReal.tsum_comm]
    congr 1; funext g
    rw [ENNReal.tsum_mul_left, sum_U_right, mul_one]
  · rfl

theorem two_pow_ell_le (i : Fin L.length) : 2 ^ ell L i ≤ i.val + 1 := by
  unfold ell
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 (by omega)

theorem inv_le_half_pow (i : Fin L.length) :
    ((i.val + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (2⁻¹ : ℝ≥0∞) ^ ell L i := by
  rw [← ENNReal.inv_pow]
  apply ENNReal.inv_le_inv.2
  have := two_pow_ell_le L i
  exact_mod_cast this

theorem inner_bound (k : ℕ) (hT : ∀ g m, T L k (g, m) ≤ S L k m * 2⁻¹ ^ m)
    (i : Fin L.length) (m : ℕ) (g' : G) :
    ∑' g, T L k (g, m) * U L i (g⁻¹ * g') ≤ S L k m * 2⁻¹ ^ max m (ell L i) := by
  rcases le_total m (ell L i) with h | h
  · rw [max_eq_right h]
    calc ∑' g, T L k (g, m) * U L i (g⁻¹ * g') ≤ ∑' g, T L k (g, m) * 2⁻¹ ^ ell L i :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul_right ((U_le L i _).trans (inv_le_half_pow L i)) _
      _ = S L k m * 2⁻¹ ^ ell L i := by rw [ENNReal.tsum_mul_right]; rfl
  · rw [max_eq_left h]
    calc ∑' g, T L k (g, m) * U L i (g⁻¹ * g') ≤ ∑' g, S L k m * 2⁻¹ ^ m * U L i (g⁻¹ * g') :=
          ENNReal.tsum_le_tsum fun g => mul_le_mul_left (hT g m) _
      _ = S L k m * 2⁻¹ ^ m := by rw [ENNReal.tsum_mul_left, sum_U_left, mul_one]

theorem T_bound (k : ℕ) : ∀ g m, T L k (g, m) ≤ S L k m * 2⁻¹ ^ m := by
  induction k with
  | zero =>
    intro g m
    rw [S_zero]
    simp only [T, PMF.pure_apply]
    by_cases h : (g, m) = (1, 0)
    · have hm : m = 0 := (Prod.ext_iff.1 h).2
      have hg : g = 1 := (Prod.ext_iff.1 h).1
      simp [hg, hm]
    · simp [h]
  | succ k ih =>
    intro g' m'
    rw [T_succ_apply, S_succ, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [mul_assoc, ← ENNReal.tsum_mul_right]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun m => ?_) _
    split_ifs with hc
    · rw [hc]; exact inner_bound L k ih i m g'
    · simp only [zero_mul, le_refl]

theorem cp_apply (k : ℕ) (g : G) : convolutionPower L.Q k g = ∑' m, T L k (g, m) := by
  rw [← T_fst, PMF.map_apply, ENNReal.tsum_prod' (α := G) (β := ℕ)]
  rw [tsum_eq_single g]
  · congr 1; funext m; simp
  · intro g0 hg0
    simp [Ne.symm hg0]

theorem cp_le (k : ℕ) (g : G) : convolutionPower L.Q k g ≤ ∑' m, S L k m * 2⁻¹ ^ m := by
  rw [cp_apply]
  exact ENNReal.tsum_le_tsum fun m => T_bound L k g m

section Supp
variable (n : ℕ) (hell : ∀ i, ell L i ≤ n)
include hell

theorem S_zero_of_gt (k m : ℕ) (hm : n < m) : S L k m = 0 := by
  induction k generalizing m with
  | zero => rw [S_zero, if_neg (by omega)]
  | succ k ih =>
    rw [S_succ]
    refine ENNReal.tsum_eq_zero.2 fun i => ?_
    rw [ENNReal.tsum_eq_zero.2, mul_zero]
    intro m0
    split_ifs with hc
    · have h1 := hell i
      have : max m0 (ell L i) = m0 := by
        rcases le_total m0 (ell L i) with h | h
        · rw [max_eq_right h] at hc; omega
        · exact max_eq_left h
      rw [this] at hc
      rw [← hc]; exact ih m hm
    · rfl

end Supp

noncomputable def cE (r : ℕ) : ℝ≥0∞ := ∑' i, Wt L i * (if ell L i ≤ r then 1 else 0)

noncomputable def Fc (k r : ℕ) : ℝ≥0∞ := ∑' m, if m ≤ r then S L k m else 0

theorem Fc_zero (r : ℕ) : Fc L 0 r = 1 := by
  unfold Fc
  rw [tsum_eq_single 0]
  · simp [S_zero]
  · intro m hm; simp [S_zero, hm]

theorem Fc_succ (k r : ℕ) : Fc L (k + 1) r = cE L r * Fc L k r := by
  unfold Fc cE
  have step1 : ∀ m', (if m' ≤ r then S L (k + 1) m' else 0) =
      ∑' i, ∑' m, (if m' ≤ r ∧ m' = max m (ell L i) then Wt L i * S L k m else 0) := by
    intro m'
    rw [S_succ]
    by_cases hr : m' ≤ r
    · rw [if_pos hr]
      congr 1; funext i
      rw [← ENNReal.tsum_mul_left]
      congr 1; funext m
      by_cases hc : m' = max m (ell L i)
      · rw [if_pos hc, if_pos ⟨hr, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2), mul_zero]
    · simp [hr]
  simp_rw [step1]
  rw [swap3]
  have step3 : ∀ i m, (∑' m' : ℕ, (if m' ≤ r ∧ m' = max m (ell L i) then Wt L i * S L k m else 0))
      = (Wt L i * (if ell L i ≤ r then 1 else 0)) * (if m ≤ r then S L k m else 0) := by
    intro i m
    rw [tsum_eq_single (max m (ell L i))]
    · by_cases h1 : m ≤ r <;> by_cases h2 : ell L i ≤ r <;> simp [h1, h2, max_le_iff]
    · intro m' hm'; rw [if_neg (fun h => hm' h.2)]
  simp_rw [step3, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

theorem Fc_pow (k r : ℕ) : Fc L k r = cE L r ^ k := by
  induction k with
  | zero => rw [Fc_zero, pow_zero]
  | succ k ih => rw [Fc_succ, ih, pow_succ, mul_comm]

theorem Fc_eq_sum (k r : ℕ) : Fc L k r = ∑ m ∈ Finset.range (r + 1), S L k m := by
  unfold Fc
  rw [tsum_eq_sum (s := Finset.range (r + 1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hm)]
  · intro m hm
    rw [if_neg]
    simpa [Nat.lt_succ_iff] using hm

theorem S_le_one (k m : ℕ) : S L k m ≤ 1 := by
  unfold S
  calc ∑' g, T L k (g, m) ≤ ∑' p : G × ℕ, T L k p :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun g => (g, m))
          (fun a b h => (Prod.ext_iff.1 h).1) _
    _ = 1 := PMF.tsum_coe _

theorem S_ne_top (k m : ℕ) : S L k m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (S_le_one L k m)

noncomputable def c (r : ℕ) : ℝ := ∑ i, L.weight i * (if ell L i ≤ r then 1 else 0)

theorem cE_toReal (r : ℕ) : (cE L r).toReal = c L r := by
  unfold cE c
  rw [tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, Wt_apply, ENNReal.toReal_ofReal ((layer_decomposition L).1 i)]
    split_ifs <;> simp
  · intro i _
    exact ENNReal.mul_ne_top (by rw [Wt_apply]; exact ENNReal.ofReal_ne_top) (by split_ifs <;> simp)

theorem cum_real (k r : ℕ) :
    ∑ m ∈ Finset.range (r + 1), (S L k m).toReal = c L r ^ k := by
  rw [← ENNReal.toReal_sum (fun m _ => S_ne_top L k m), ← Fc_eq_sum, Fc_pow, ENNReal.toReal_pow,
    cE_toReal]

theorem abel (a : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), a m * (2⁻¹ : ℝ) ^ m =
      (2⁻¹ : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), a m +
        ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * ∑ m ∈ Finset.range (r + 1), a m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun r => (2⁻¹ : ℝ) ^ (r + 1) * _),
      Finset.sum_range_succ (fun m => a m) (n + 1)]
    ring

section Real
variable (n : ℕ) (hell : ∀ i, ell L i ≤ n)
include hell

noncomputable def E (k : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), (S L k m).toReal * (2⁻¹ : ℝ) ^ m

theorem mass_cp_le (k : ℕ) (g : G) : mass (convolutionPower L.Q k) g ≤ E L n k := by
  unfold mass E
  have h1 := cp_le L k g
  rw [tsum_eq_sum (s := Finset.range (n + 1))] at h1
  · have hne : (∑ m ∈ Finset.range (n + 1), S L k m * 2⁻¹ ^ m) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun m _ => ENNReal.mul_ne_top (S_ne_top L k m)
        (ENNReal.pow_ne_top (by simp))
    refine (ENNReal.toReal_mono hne h1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_sum (fun m _ => ENNReal.mul_ne_top (S_ne_top L k m)
        (ENNReal.pow_ne_top (by simp)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp
  · intro m hm
    rw [S_zero_of_gt L n hell k m (by simpa [Nat.lt_succ_iff] using hm), zero_mul]

theorem c_n : c L n = 1 := by
  unfold c
  have : ∀ i, (if ell L i ≤ n then (1:ℝ) else 0) = 1 := fun i => if_pos (hell i)
  simp_rw [this, mul_one]; exact (layer_decomposition L).2.1

theorem E_eq (k : ℕ) : E L n k = (2⁻¹ : ℝ) ^ n +
    ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * c L r ^ k := by
  unfold E
  rw [abel, cum_real, c_n L n hell, one_pow, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cum_real]

end Real

end Joint

section Poisson

theorem pw_nonneg (rate : ℝ) (hrate : 0 ≤ rate) (k : ℕ) : 0 ≤ poissonWeight rate k := by
  unfold poissonWeight; positivity

theorem hasSum_pw_pow (rate x : ℝ) :
    HasSum (fun k => poissonWeight rate k * x ^ k) (Real.exp (rate * (x - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (rate * x)).mul_left (Real.exp (-rate))
  have hf : (fun k => poissonWeight rate k * x ^ k) =
      fun i => Real.exp (-rate) * ((rate * x) ^ i / ↑i.factorial) := by
    funext k; unfold poissonWeight; rw [mul_pow]; ring
  have hv : Real.exp (rate * (x - 1)) = Real.exp (-rate) * NormedSpace.exp (rate * x) := by
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; ring_nf
  rw [hf, hv]; exact h

theorem hasSum_pw (rate : ℝ) : HasSum (fun k => poissonWeight rate k) 1 := by
  have := hasSum_pw_pow rate 1
  simpa using this

end Poisson

section Main
variable [Group G] (L : LayerData G) (n : ℕ) (hell : ∀ i, ell L i ≤ n)
include hell

theorem hasSum_E (rate : ℝ) :
    HasSum (fun k => poissonWeight rate k * E L n k)
      ((2⁻¹ : ℝ) ^ n + ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1))) := by
  have h1 : (fun k => poissonWeight rate k * E L n k) = fun k =>
      (2⁻¹ : ℝ) ^ n * poissonWeight rate k +
        ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * (poissonWeight rate k * c L r ^ k) := by
    funext k
    rw [E_eq L n hell, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun r _ => ?_; ring
  rw [h1]
  refine HasSum.add ?_ ?_
  · simpa using (hasSum_pw rate).mul_left ((2⁻¹ : ℝ) ^ n)
  · exact hasSum_sum fun r _ => (hasSum_pw_pow rate (c L r)).mul_left _

end Main

section LP
variable [Group G]

theorem mass_le_one (p : PMF G) (g : G) : mass p g ≤ 1 := by
  unfold mass
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one g)

theorem mass_nonneg (p : PMF G) (g : G) : 0 ≤ mass p g := ENNReal.toReal_nonneg

theorem lp_bdd (p : PMF G) : BddAbove (Set.range (mass p)) :=
  ⟨1, by rintro _ ⟨g, rfl⟩; exact mass_le_one p g⟩

theorem le_lp (p : PMF G) (g : G) : mass p g ≤ largestPoint (mass p) :=
  le_csSup (lp_bdd p) ⟨g, rfl⟩

theorem lp_nonneg (p : PMF G) : 0 ≤ largestPoint (mass p) :=
  (mass_nonneg p 1).trans (le_lp p 1)

theorem lp_le (p : PMF G) (B : ℝ) (h : ∀ g, mass p g ≤ B) : largestPoint (mass p) ≤ B :=
  csSup_le ⟨mass p 1, 1, rfl⟩ (by rintro _ ⟨g, rfl⟩; exact h g)

theorem first_conj (Q : PMF G) (rate : ℝ) (hrate : 0 ≤ rate) :
    largestPoint (compoundPoissonPoint Q rate) ≤
      ∑' k : ℕ, poissonWeight rate k * largestPoint (mass (convolutionPower Q k)) := by
  have hs := (hasSum_pw rate).summable
  show sSup (Set.range (compoundPoissonPoint Q rate)) ≤ _
  refine csSup_le ⟨compoundPoissonPoint Q rate 1, 1, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  unfold compoundPoissonPoint
  refine Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (le_lp (convolutionPower Q k) g) (pw_nonneg rate hrate k)) ?_ ?_
  · exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pw_nonneg rate hrate k) (mass_nonneg _ _))
      (fun k => by
        have := mul_le_mul_of_nonneg_left (mass_le_one (convolutionPower Q k) g) (pw_nonneg rate hrate k)
        simpa using this) hs
  · exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pw_nonneg rate hrate k) (lp_nonneg _))
      (fun k => by
        have := mul_le_mul_of_nonneg_left (lp_le (convolutionPower Q k) 1
          (mass_le_one _)) (pw_nonneg rate hrate k)
        simpa using this) hs

variable (L : LayerData G) (n : ℕ) (hell : ∀ i, ell L i ≤ n)
include hell

theorem tsum_lp_le (rate : ℝ) (hrate : 0 ≤ rate) :
    ∑' k : ℕ, poissonWeight rate k * largestPoint (mass (convolutionPower L.Q k)) ≤
      (2⁻¹ : ℝ) ^ n + ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1)) := by
  have hE := hasSum_E L n hell rate
  rw [← hE.tsum_eq]
  have hle : ∀ k, poissonWeight rate k * largestPoint (mass (convolutionPower L.Q k)) ≤
      poissonWeight rate k * E L n k := fun k =>
    mul_le_mul_of_nonneg_left (lp_le _ _ (mass_cp_le L n hell k)) (pw_nonneg rate hrate k)
  refine Summable.tsum_le_tsum hle ?_ hE.summable
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pw_nonneg rate hrate k) (lp_nonneg _)) hle
    hE.summable

end LP

section Scale
variable [Group G] (L : LayerData G) (n : ℕ) (hell : ∀ i, ell L i ≤ n)

noncomputable def sm (r : ℕ) : ℝ := ∑ i, if ell L i = r then L.weight i else 0

theorem scaleMass_eq (r : Fin (L.length + 1)) : L.scaleMass r = sm L r.val := rfl

theorem sm_nonneg (r : ℕ) : 0 ≤ sm L r :=
  Finset.sum_nonneg fun i _ => by split_ifs; exact (layer_decomposition L).1 i; exact le_refl _

include hell

theorem sm_zero_of_gt (r : ℕ) (hr : n < r) : sm L r = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [if_neg]; have := hell i; omega

theorem sum_sm_mul (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (n + 1), sm L r * f r = ∑ i, L.weight i * f (ell L i) := by
  unfold sm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (ell L i)]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · intro h; exfalso; apply h; simp only [Finset.mem_range]; have := hell i; omega

theorem sum_sm : ∑ r ∈ Finset.range (n + 1), sm L r = 1 := by
  have := sum_sm_mul L n hell (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; exact (layer_decomposition L).2.1

noncomputable def P : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun r => ENNReal.ofReal (sm L r.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => sm_nonneg L r.val)]
    rw [Fin.sum_univ_eq_sum_range (fun r => sm L r) (n + 1), sum_sm L n hell, ENNReal.ofReal_one])

theorem mass_P (r : Fin (n + 1)) : mass (P L n hell) r = sm L r.val := by
  unfold mass P
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (sm_nonneg L r.val)]

theorem mean_P (f : ℕ → ℝ) :
    mean (P L n hell) (fun r => f r.val) = ∑ i, L.weight i * f (ell L i) := by
  unfold mean
  simp_rw [mass_P]
  rw [Fin.sum_univ_eq_sum_range (fun r => sm L r * f r) (n + 1), sum_sm_mul L n hell]

theorem sum_ext (hnl : n ≤ L.length) (f : ℕ → ℝ) :
    ∑ r : Fin (L.length + 1), sm L r.val * f r.val =
      ∑ r : Fin (n + 1), sm L r.val * f r.val := by
  rw [Fin.sum_univ_eq_sum_range (fun r => sm L r * f r) (L.length + 1),
    Fin.sum_univ_eq_sum_range (fun r => sm L r * f r) (n + 1)]
  symm
  apply Finset.sum_subset
  · intro r; simp only [Finset.mem_range]; omega
  · intro r _ hr
    simp only [Finset.mem_range] at hr
    rw [sm_zero_of_gt L n hell r (by omega), zero_mul]

theorem entropy_P (hnl : n ≤ L.length) :
    finiteEntropy (P L n hell) = FuchsVdGraaf.entropy L.scaleMass := by
  unfold finiteEntropy FuchsVdGraaf.entropy
  simp_rw [mass_P, scaleMass_eq]
  rw [sum_ext L n hell hnl (fun r => Real.logb 2 (sm L r))]

theorem meanval_P (hnl : n ≤ L.length) :
    mean (P L n hell) (fun k => (k.val : ℝ)) = L.scaleMean := by
  unfold mean LayerData.scaleMean
  simp_rw [mass_P, scaleMass_eq]
  rw [sum_ext L n hell hnl (fun r => (r : ℝ))]

theorem tail_P (r : ℕ) :
    mean (P L n hell) (fun k => if r + 1 ≤ k.val then 1 else 0) = 1 - c L r := by
  rw [mean_P L n hell (fun k => if r + 1 ≤ k then 1 else 0)]
  have h1 : (1:ℝ) - c L r = ∑ i, (L.weight i - L.weight i * (if ell L i ≤ r then 1 else 0)) := by
    rw [Finset.sum_sub_distrib, (layer_decomposition L).2.1]; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ell L i ≤ r
  · rw [if_neg (by omega), if_pos h]; ring
  · rw [if_pos (by omega), if_neg h]; ring

end Scale

section Final
variable [Group G] (L : LayerData G) (n : ℕ) (hell : ∀ i, ell L i ≤ n)
include hell

theorem c_bounds (r : ℕ) : 0 ≤ c L r ∧ c L r ≤ 1 := by
  have hw := (layer_decomposition L).1
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by split_ifs <;> norm_num)
  · rw [← (layer_decomposition L).2.1]
    exact Finset.sum_le_sum fun i _ => by
      have := hw i
      split_ifs <;> nlinarith

theorem exp_key (rate : ℝ) (r : ℕ) :
    Real.exp (rate * (c L r - 1)) ≤
      Real.exp (max ((n : ℝ) * Real.log 2 - rate) 0) * (2 : ℝ) ^ (-((n : ℝ) * (1 - c L r))) := by
  obtain ⟨h0, h1⟩ := c_bounds L n hell r
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_total 0 ((n : ℝ) * Real.log 2 - rate) with hA | hA
  · rw [max_eq_left hA]; nlinarith
  · rw [max_eq_right hA]; nlinarith

theorem final_L (rate : ℝ) (hn : 0 < n) (hnl : n ≤ L.length) :
    (2⁻¹ : ℝ) ^ n + ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1)) ≤
      C₀ * Real.exp (max ((n : ℝ) * Real.log 2 - rate) 0) * (2 : ℝ) ^ (-L.supportEntropy) := by
  set X := Real.exp (max ((n : ℝ) * Real.log 2 - rate) 0) with hXdef
  have hX1 : 1 ≤ X := Real.one_le_exp (le_max_right _ _)
  have hTS := threshold_sum_bound n hn (P L n hell)
  have hLS := layer_scale_entropy L
  rw [entropy_P L n hell hnl, meanval_P L n hell hnl] at hTS
  simp_rw [tail_P L n hell] at hTS
  have hpow_n : (2⁻¹ : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hterm : ∀ r : ℕ, (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1)) ≤
      X * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℝ) - (n : ℝ) * (1 - c L r))) := by
    intro r
    have h1 := exp_key L n hell rate r
    have h2 : (2 : ℝ) ^ (-(r : ℝ) - (n : ℝ) * (1 - c L r)) =
        (2⁻¹ : ℝ) ^ r * (2 : ℝ) ^ (-((n : ℝ) * (1 - c L r))) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg (by norm_num), Real.rpow_natCast,
        inv_pow]
    rw [h2, pow_succ]
    have h3 : 0 ≤ (2⁻¹ : ℝ) ^ r * 2⁻¹ := by positivity
    calc (2⁻¹ : ℝ) ^ r * 2⁻¹ * Real.exp (rate * (c L r - 1)) ≤
        (2⁻¹ : ℝ) ^ r * 2⁻¹ * (X * (2 : ℝ) ^ (-((n : ℝ) * (1 - c L r)))) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by ring
  have hsum : ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1)) ≤
      X * ((1 / 2 : ℝ) * ∑ r : Fin n, (2 : ℝ) ^ (-(r.val : ℝ) - (n : ℝ) * (1 - c L r.val))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_range (fun r => (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1)))]
    exact Finset.sum_le_sum fun r _ => by rw [← mul_assoc]; rw [mul_assoc]; exact hterm r
  have hfirst : (2⁻¹ : ℝ) ^ n ≤ X * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [hpow_n]
    have : 0 ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    nlinarith
  have hH : (2 : ℝ) ^ (-FuchsVdGraaf.entropy L.scaleMass - L.scaleMean) ≤
      2 * (2 : ℝ) ^ (-L.supportEntropy) := by
    have : (2 : ℝ) * (2 : ℝ) ^ (-L.supportEntropy) = (2 : ℝ) ^ (1 - L.supportEntropy) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
    rw [this]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hk : 0 ≤ 8 + 4 * Real.sqrt 2 := by positivity
  have hXpos : 0 ≤ X := by linarith
  calc (2⁻¹ : ℝ) ^ n + ∑ r ∈ Finset.range n, (2⁻¹ : ℝ) ^ (r + 1) * Real.exp (rate * (c L r - 1))
      ≤ X * ((2 : ℝ) ^ (-(n : ℝ)) + (1 / 2 : ℝ) *
          ∑ r : Fin n, (2 : ℝ) ^ (-(r.val : ℝ) - (n : ℝ) * (1 - c L r.val))) := by
        rw [mul_add]; linarith
    _ ≤ X * ((8 + 4 * Real.sqrt 2) * (2 * (2 : ℝ) ^ (-L.supportEntropy))) := by
        apply mul_le_mul_of_nonneg_left _ hXpos
        refine hTS.trans ?_
        exact mul_le_mul_of_nonneg_left hH hk
    _ = C₀ * X * (2 : ℝ) ^ (-L.supportEntropy) := by unfold C₀; ring

end Final

section MK
variable [Group G] (Q : PMF G) (hQ : Q.support.Finite)

theorem mk_hell (i : Fin (mkLayer Q hQ).length) :
    ell (mkLayer Q hQ) i ≤ Nat.log2 hQ.toFinset.card := by
  unfold ell
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  apply Nat.log_mono_right
  have := i.2
  change i.val < hQ.toFinset.card at this
  omega

theorem mk_hnl : Nat.log2 hQ.toFinset.card ≤ (mkLayer Q hQ).length := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 _

theorem mk_hn (hs : 2 ≤ hQ.toFinset.card) : 0 < Nat.log2 hQ.toFinset.card := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_pos (by norm_num) hs

theorem mk_entropy : (mkLayer Q hQ).supportEntropy = supportedEntropy Q hQ := by
  unfold LayerData.supportEntropy supportedEntropy FuchsVdGraaf.entropy
  letI := hQ.fintype
  congr 1
  have hb : Function.Bijective (fun i : Fin hQ.toFinset.card =>
      (⟨pt Q hQ i, (pt_covers Q hQ _).2 ⟨i, rfl⟩⟩ : Q.support)) := by
    constructor
    · intro i j h
      have h' := congrArg (fun x : Q.support => (x : G)) h
      simp only at h'
      exact pt_injective Q hQ h'
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi⟩ := (pt_covers Q hQ g).1 hg
      exact ⟨i, Subtype.ext hi⟩
  exact hb.sum_comp (fun g : Q.support => mass Q g.val * Real.logb 2 (mass Q g.val))

end MK

end CZ_CP

open CZ_CP in
theorem solution {G : Type} [Group G] (Q : PMF G)
    (hQ : Q.support.Finite) (hs : 2 ≤ hQ.toFinset.card) (rate : ℝ) (hrate : 0 ≤ rate) :
    largestPoint (compoundPoissonPoint Q rate) ≤
      (∑' k : ℕ, poissonWeight rate k * largestPoint (mass (convolutionPower Q k))) ∧
    (∑' k : ℕ, poissonWeight rate k * largestPoint (mass (convolutionPower Q k))) ≤
      C₀ * Real.exp (max ((Nat.log2 hQ.toFinset.card : ℝ) * Real.log 2 - rate) 0) *
        (2 : ℝ) ^ (-supportedEntropy Q hQ) := by
  refine ⟨first_conj Q rate hrate, ?_⟩
  have h1 := tsum_lp_le (mkLayer Q hQ) (Nat.log2 hQ.toFinset.card) (mk_hell Q hQ) rate hrate
  have h2 := final_L (mkLayer Q hQ) (Nat.log2 hQ.toFinset.card) (mk_hell Q hQ) rate
    (mk_hn Q hQ hs) (mk_hnl Q hQ)
  rw [mk_entropy] at h2
  exact h1.trans h2
