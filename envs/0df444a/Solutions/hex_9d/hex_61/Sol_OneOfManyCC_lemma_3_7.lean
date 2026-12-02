-- Prove2me | solution 1 for OneOfManyCC.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:06:46.548777+00:00
-- url     : https://prove2.me/submissions/30179546-7f95-4ed8-8120-8c4de24d075d

import Mathlib
import Definitions.hex_6b.hex_cf.Def_OneOfManyCC_Formula
import Definitions.hex_66.hex_e1.Def_OneOfManyCC_mass

section
namespace OneOfManyCC
namespace Dev
namespace Valiant

variable {Z : Type} {F : Set (Z → Bool)}

def maj3 {L : Type} (a b c : Formula L) : Formula L :=
  Formula.or (Formula.and a b) (Formula.or (Formula.and b c) (Formula.and a c))

theorem maj3_depth {L : Type} (a b c : Formula L) :
    (maj3 a b c).depth ≤ max (max a.depth b.depth) c.depth + 3 := by
  simp only [maj3, Formula.depth]
  omega

theorem maj3_eval {L : Type} (v : L → Z → Bool) (a b c : Formula L) (z : Z) :
    (maj3 a b c).eval v z = ((a.eval v z && b.eval v z) ||
      ((b.eval v z && c.eval v z) || (a.eval v z && c.eval v z))) := by
  simp [maj3, Formula.eval]

noncomputable def U (f : Bool) (x : Bool) : ℝ := if x = f then 1 else 0

theorem U_maj (f x y c : Bool) :
    U f ((x && y) || ((y && c) || (x && c))) =
      U f x * U f y + U f y * U f c + U f x * U f c - 2 * (U f x * U f y * U f c) := by
  cases x <;> cases y <;> cases c <;> cases f <;> simp [U] <;> norm_num

noncomputable def Cor {ι : Type} [Fintype ι] (f : Z → Bool) (w : ι → ℝ)
    (H : ι → Formula F) (z : Z) : ℝ :=
  ∑ i, w i * U (f z) ((H i).eval (fun l => l.1) z)

theorem sum3 {ι : Type} [Fintype ι] (A B C : ι → ℝ) :
    ∑ p : ι × ι × ι, A p.1 * B p.2.1 * C p.2.2 = (∑ a, A a) * (∑ b, B b) * (∑ c, C c) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul_sum]

theorem U_le_one (f x : Bool) : U f x ≤ 1 := by unfold U; split_ifs <;> norm_num

theorem cor_le_one {ι : Type} [Fintype ι] (f : Z → Bool) (w : ι → ℝ) (H : ι → Formula F)
    (hw : w ∈ stdSimplex ℝ ι) (z : Z) : Cor f w H z ≤ 1 := by
  calc Cor f w H z ≤ ∑ i, w i := by
        apply Finset.sum_le_sum
        intro i _
        have := hw.1 i
        have := U_le_one (f z) ((H i).eval (fun l => l.1) z)
        nlinarith
    _ = 1 := hw.2

noncomputable def g (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3

theorem g_mono {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ 1) (hax : a ≤ x) : g a ≤ g x := by
  unfold g
  have h0 : 0 ≤ x - a := by linarith
  have : g x - g a = (x - a) * (3 * (x + a) - 2 * (x ^ 2 + x * a + a ^ 2)) := by unfold g; ring
  have h2 : 0 ≤ 3 * (x + a) - 2 * (x ^ 2 + x * a + a ^ 2) := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg (le_trans ha hax) (sub_nonneg.2 hx),
      mul_nonneg ha (sub_nonneg.2 (le_trans hax hx)), mul_nonneg ha h0]
  unfold g at this
  nlinarith [mul_nonneg h0 h2]

theorem step {ι : Type} [Fintype ι] (f : Z → Bool) (w : ι → ℝ) (H : ι → Formula F)
    (hw : w ∈ stdSimplex ℝ ι) :
    ∃ (w' : ι × ι × ι → ℝ) (H' : ι × ι × ι → Formula F), w' ∈ stdSimplex ℝ (ι × ι × ι) ∧
      (∀ p, (H' p).depth ≤ max (max (H p.1).depth (H p.2.1).depth) (H p.2.2).depth + 3) ∧
      ∀ z, Cor f w' H' z = g (Cor f w H z) := by
  refine ⟨fun p => w p.1 * w p.2.1 * w p.2.2, fun p => maj3 (H p.1) (H p.2.1) (H p.2.2),
    ⟨fun p => mul_nonneg (mul_nonneg (hw.1 _) (hw.1 _)) (hw.1 _), ?_⟩,
    fun p => maj3_depth _ _ _, ?_⟩
  · have := sum3 w w w
    simp only at this ⊢
    rw [this, hw.2]; norm_num
  · intro z
    have hs : ∑ i, w i = 1 := hw.2
    set u : ι → ℝ := fun i => U (f z) ((H i).eval (fun l => l.1) z) with hu
    have key : ∀ p : ι × ι × ι, w p.1 * w p.2.1 * w p.2.2 *
        U (f z) ((maj3 (H p.1) (H p.2.1) (H p.2.2)).eval (fun l => l.1) z) =
        (w p.1 * u p.1) * (w p.2.1 * u p.2.1) * w p.2.2
        + w p.1 * (w p.2.1 * u p.2.1) * (w p.2.2 * u p.2.2)
        + (w p.1 * u p.1) * w p.2.1 * (w p.2.2 * u p.2.2)
        - 2 * ((w p.1 * u p.1) * (w p.2.1 * u p.2.1) * (w p.2.2 * u p.2.2)) := by
      intro p
      rw [maj3_eval, U_maj]
      simp only [hu]
      ring
    have hC : Cor f w H z = ∑ i, w i * u i := rfl
    unfold Cor
    simp only [key]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum3 (fun i => w i * u i) (fun i => w i * u i) w,
      sum3 w (fun i => w i * u i) (fun i => w i * u i),
      sum3 (fun i => w i * u i) w (fun i => w i * u i), ← Finset.mul_sum,
      sum3 (fun i => w i * u i) (fun i => w i * u i) (fun i => w i * u i), hs]
    show _ = g (∑ i, w i * u i)
    unfold g
    ring

theorem iter (f : Z → Bool) (d : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hs : ∀ n, a (n + 1) ≤ g (a n))
    {ι : Type} [Fintype ι] (w : ι → ℝ) (H : ι → Formula F) (hw : w ∈ stdSimplex ℝ ι)
    (hd : ∀ i, (H i).depth ≤ d) (h0 : ∀ z, a 0 ≤ Cor f w H z) :
    ∀ n : ℕ, ∃ (ι' : Type) (_ : Fintype ι') (w' : ι' → ℝ) (H' : ι' → Formula F),
      w' ∈ stdSimplex ℝ ι' ∧ (∀ i, (H' i).depth ≤ d + 3 * n) ∧ ∀ z, a n ≤ Cor f w' H' z := by
  intro n
  induction n with
  | zero => exact ⟨ι, inferInstance, w, H, hw, by simpa using hd, h0⟩
  | succ n ih =>
    obtain ⟨ι', _, w', H', hw', hd', hc'⟩ := ih
    obtain ⟨w'', H'', hw'', hdep, hcor⟩ := step f w' H' hw'
    refine ⟨ι' × ι' × ι', inferInstance, w'', H'', hw'', ?_, ?_⟩
    · intro p
      have := hdep p
      have h1 := hd' p.1
      have h2 := hd' p.2.1
      have h3 := hd' p.2.2
      omega
    · intro z
      rw [hcor]
      exact (hs n).trans (g_mono (ha n).1 (cor_le_one f w' H' hw' z) (hc' z))


theorem cor_eq_mass {ι : Type} [Fintype ι] (f : Z → Bool) (w : ι → ℝ) (H : ι → Formula F)
    (z : Z) : Cor f w H z = mass w {i | (H i).eval (fun l => l.1) z = f z} := by
  unfold Cor mass U
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (H i).eval (fun l => l.1) z = f z <;> simp [Set.indicator, h]

noncomputable def a1 (ε : ℝ) (n : ℕ) : ℝ := 1 / 2 + min (1 / 4) ((11 / 8) ^ n * ε)

theorem a1_ok (ε : ℝ) (hε : 0 < ε) : (∀ n, 0 ≤ a1 ε n ∧ a1 ε n ≤ 1) ∧
    ∀ n, a1 ε (n + 1) ≤ g (a1 ε n) := by
  have hr : ∀ n : ℕ, 0 < (11 / 8 : ℝ) ^ n * ε := fun n => by positivity
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have := hr n
    unfold a1
    have h1 : min (1 / 4 : ℝ) ((11 / 8) ^ n * ε) ≤ 1 / 4 := min_le_left _ _
    have h2 : 0 < min (1 / 4 : ℝ) ((11 / 8) ^ n * ε) := lt_min (by norm_num) this
    constructor <;> linarith
  · have hrn := hr n
    set r := (11 / 8 : ℝ) ^ n * ε with hrdef
    have hr' : (11 / 8 : ℝ) ^ (n + 1) * ε = 11 / 8 * r := by rw [hrdef, pow_succ]; ring
    unfold a1
    rw [hr']
    set e := min (1 / 4 : ℝ) r with he
    have h1 : e ≤ 1 / 4 := min_le_left _ _
    have h2 : 0 < e := lt_min (by norm_num) hrn
    have h3 : min (1 / 4 : ℝ) (11 / 8 * r) ≤ 11 / 8 * e := by
      rcases min_cases (1 / 4 : ℝ) r with ⟨h, _⟩ | ⟨h, _⟩
      · rw [he, h]; exact (min_le_left _ _).trans (by norm_num)
      · rw [he, h]; exact min_le_right _ _
    unfold g
    nlinarith [mul_nonneg h2.le (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h2.le h2.le) (sub_nonneg.2 h1)]

noncomputable def a2 (s : ℕ) : ℝ := 1 - (3 / 4 : ℝ) ^ (2 ^ s) / 3

theorem a2_ok : (∀ n, 0 ≤ a2 n ∧ a2 n ≤ 1) ∧ ∀ n, a2 (n + 1) ≤ g (a2 n) := by
  have hq : ∀ n : ℕ, 0 ≤ (3 / 4 : ℝ) ^ (2 ^ n) ∧ (3 / 4 : ℝ) ^ (2 ^ n) ≤ 1 := fun n =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  refine ⟨fun n => ⟨?_, ?_⟩, fun n => ?_⟩
  · have := hq n; unfold a2; linarith
  · have := hq n; unfold a2; linarith
  · have h := hq n
    have hp : (3 / 4 : ℝ) ^ (2 ^ (n + 1)) = ((3 / 4 : ℝ) ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    unfold a2 g
    rw [hp]
    set q := (3 / 4 : ℝ) ^ (2 ^ n)
    nlinarith [pow_nonneg h.1 3]

theorem a1_t (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    3 / 4 ≤ a1 ε (3 * ⌈Real.logb 2 (1 / ε)⌉₊) := by
  have hL : (1 / ε) = (2 : ℝ) ^ (Real.logb 2 (1 / ε)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
  have h1 : (1 / ε) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (1 / ε)⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    conv_lhs => rw [hL]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have h2 : (2 : ℝ) ^ (⌈Real.logb 2 (1 / ε)⌉₊ : ℕ) ≤ (11 / 8 : ℝ) ^ (3 * ⌈Real.logb 2 (1 / ε)⌉₊) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : 1 ≤ (11 / 8 : ℝ) ^ (3 * ⌈Real.logb 2 (1 / ε)⌉₊) * ε := by
    have : 1 / ε * ε ≤ (11 / 8 : ℝ) ^ (3 * ⌈Real.logb 2 (1 / ε)⌉₊) * ε :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hε.le
    rwa [one_div_mul_cancel hε.ne'] at this
  unfold a1
  rw [min_eq_left (by linarith)]
  norm_num

theorem extract {ι : Type} [Fintype ι] [Fintype Z] (f : Z → Bool) (w : ι → ℝ) (H : ι → Formula F)
    (hw : w ∈ stdSimplex ℝ ι) (e : ℝ) (hc : ∀ z, 1 - e ≤ Cor f w H z)
    (he : (Fintype.card Z : ℝ) * e < 1) : ∃ i, ∀ z, (H i).eval (fun l => l.1) z = f z := by
  by_contra hcon
  push Not at hcon
  have hs : ∑ i, w i = 1 := hw.2
  have h1 : ∀ z, 1 - Cor f w H z = ∑ i, w i * (1 - U (f z) ((H i).eval (fun l => l.1) z)) := by
    intro z
    unfold Cor
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs]
  have h2 : ∑ z, (1 - Cor f w H z) = ∑ i, w i * ∑ z, (1 - U (f z) ((H i).eval (fun l => l.1) z)) := by
    simp only [h1, Finset.mul_sum]
    exact Finset.sum_comm
  have h3 : ∀ i, 1 ≤ ∑ z, (1 - U (f z) ((H i).eval (fun l => l.1) z)) := by
    intro i
    obtain ⟨z, hz⟩ := hcon i
    have hnn : ∀ z', 0 ≤ 1 - U (f z') ((H i).eval (fun l => l.1) z') := fun z' => by
      have := U_le_one (f z') ((H i).eval (fun l => l.1) z'); linarith
    have hz1 : 1 - U (f z) ((H i).eval (fun l => l.1) z) = 1 := by
      unfold U; simp [hz]
    calc (1 : ℝ) = 1 - U (f z) ((H i).eval (fun l => l.1) z) := hz1.symm
      _ ≤ _ := Finset.single_le_sum (f := fun z' => 1 - U (f z') ((H i).eval (fun l => l.1) z'))
          (fun z' _ => hnn z') (Finset.mem_univ z)
  have h4 : 1 ≤ ∑ z, (1 - Cor f w H z) := by
    rw [h2]
    calc (1 : ℝ) = ∑ i, w i * 1 := by simp [hs]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (hw.1 i)
  have h5 : ∑ z, (1 - Cor f w H z) ≤ (Fintype.card Z : ℝ) * e := by
    calc ∑ z, (1 - Cor f w H z) ≤ ∑ _z : Z, e :=
          Finset.sum_le_sum fun z _ => by linarith [hc z]
      _ = _ := by simp
  linarith


def sS (n : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 n) + 2

theorem card_q (n : ℕ) : (n : ℝ) * (3 / 4 : ℝ) ^ (2 ^ sS n) ≤ 1 := by
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have h2 : Nat.clog 2 n ≤ 2 ^ Nat.clog 2 (Nat.clog 2 n) := Nat.le_pow_clog (by norm_num) _
  have h3 : 3 * Nat.clog 2 n ≤ 2 ^ sS n := by
    unfold sS
    rw [pow_add]
    omega
  have h4 : (3 / 4 : ℝ) ^ (2 ^ sS n) ≤ (1 / 2 : ℝ) ^ Nat.clog 2 n := by
    calc (3 / 4 : ℝ) ^ (2 ^ sS n) ≤ (3 / 4 : ℝ) ^ (3 * Nat.clog 2 n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
      _ = (27 / 64 : ℝ) ^ Nat.clog 2 n := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h5 : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast h1
  calc (n : ℝ) * (3 / 4 : ℝ) ^ (2 ^ sS n) ≤ 2 ^ Nat.clog 2 n * (1 / 2 : ℝ) ^ Nat.clog 2 n :=
        mul_le_mul h5 h4 (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

theorem card_x (n : ℕ) (hn : 3 ≤ n) : 1 < Real.logb 2 (n : ℝ) := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num; linarith

theorem sS_bound (n : ℕ) (hn : 3 ≤ n) :
    (sS n : ℝ) ≤ Real.logb 2 (Real.logb 2 n) + 4 := by
  have hx := card_x n hn
  set x := Real.logb 2 (n : ℝ) with hxdef
  have hc : Nat.clog 2 n = ⌈x⌉₊ := (Real.natCeil_logb_natCast 2 n).symm
  have hcpos : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    rw [hc]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hcle : (Nat.clog 2 n : ℝ) ≤ 2 * x := by
    rw [hc]; have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith); linarith
  have h1 : Real.logb 2 (Nat.clog 2 n : ℝ) ≤ 1 + Real.logb 2 x := by
    calc Real.logb 2 (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (2 * x) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hcle
      _ = 1 + Real.logb 2 x := by
          rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have h2 : (Nat.clog 2 (Nat.clog 2 n) : ℝ) < Real.logb 2 (Nat.clog 2 n : ℝ) + 1 := by
    rw [← Real.natCeil_logb_natCast 2 (Nat.clog 2 n)]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hcpos)
  unfold sS
  push_cast
  linarith

theorem sS_small (n : ℕ) (hn : n ≤ 2) : sS n = 2 := by
  unfold sS
  have h1 : Nat.clog 2 n ≤ 1 := Nat.clog_le_of_le_pow (by interval_cases n <;> norm_num)
  have : Nat.clog 2 (Nat.clog 2 n) = 0 := Nat.clog_of_right_le_one h1 2
  omega

theorem main (Z : Type) [Fintype Z] (f : Z → Bool) (F : Set (Z → Bool)) (ε : ℝ) (d : ℕ)
    (ι : Type) [Fintype ι] (w : ι → ℝ) (H : ι → Formula F)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hw : w ∈ stdSimplex ℝ ι) (hd : ∀ i, (H i).depth ≤ d)
    (hmass : ∀ z, 1 / 2 + ε ≤ mass w {i | (H i).eval (fun l => l.1) z = f z}) :
    ∃ Hstar : Formula F,
      (Hstar.depth : ℝ) ≤
        d + 30 * (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (Fintype.card Z))) ∧
      ∀ z, Hstar.eval (fun l => l.1) z = f z := by
  have hcor : ∀ z, a1 ε 0 ≤ Cor f w H z := by
    intro z
    rw [cor_eq_mass]
    have := hmass z
    unfold a1
    have : min (1 / 4 : ℝ) ((11 / 8) ^ 0 * ε) ≤ ε := by
      calc _ ≤ (11 / 8 : ℝ) ^ 0 * ε := min_le_right _ _
        _ = ε := by simp
    linarith
  set L := Real.logb 2 (1 / ε) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [le_div_iff₀ hε]; norm_num; linarith
  obtain ⟨ha1, ha1s⟩ := a1_ok ε hε
  obtain ⟨ι1, _, w1, H1, hw1, hd1, hc1⟩ :=
    iter f d (a1 ε) ha1 ha1s w H hw hd hcor (3 * ⌈L⌉₊)
  have hc1' : ∀ z, a2 0 ≤ Cor f w1 H1 z := by
    intro z
    have := a1_t ε hε hε2
    have h2 : a2 0 = 3 / 4 := by unfold a2; norm_num
    rw [h2]
    exact this.trans (hc1 z)
  obtain ⟨ha2, ha2s⟩ := a2_ok
  obtain ⟨ι2, _, w2, H2, hw2, hd2, hc2⟩ :=
    iter f (d + 3 * (3 * ⌈L⌉₊)) a2 ha2 ha2s w1 H1 hw1 hd1 hc1' (sS (Fintype.card Z))
  have hq := card_q (Fintype.card Z)
  have hq0 : 0 ≤ (3 / 4 : ℝ) ^ (2 ^ sS (Fintype.card Z)) := by positivity
  obtain ⟨i, hi⟩ := extract f w2 H2 hw2 ((3 / 4 : ℝ) ^ (2 ^ sS (Fintype.card Z)) / 3)
    (fun z => by have := hc2 z; unfold a2 at this; exact this) (by
      have : (Fintype.card Z : ℝ) * ((3 / 4 : ℝ) ^ (2 ^ sS (Fintype.card Z)) / 3) =
        ((Fintype.card Z : ℝ) * (3 / 4 : ℝ) ^ (2 ^ sS (Fintype.card Z))) / 3 := by ring
      rw [this]; linarith)
  refine ⟨H2 i, ?_, hi⟩
  have hdi : ((H2 i).depth : ℝ) ≤ d + 3 * (3 * (⌈L⌉₊ : ℝ)) + 3 * (sS (Fintype.card Z) : ℝ) := by
    have := hd2 i
    exact_mod_cast this
  have hceil : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlx : 0 ≤ Real.logb 2 (Real.logb 2 (Fintype.card Z)) ∧
      (sS (Fintype.card Z) : ℝ) ≤ Real.logb 2 (Real.logb 2 (Fintype.card Z)) + 4 := by
    by_cases hn : 3 ≤ Fintype.card Z
    · exact ⟨Real.logb_nonneg (by norm_num) (card_x _ hn).le, sS_bound _ hn⟩
    · have hn' : Fintype.card Z ≤ 2 := by omega
      rw [sS_small _ hn']
      have : 0 ≤ Real.logb 2 (Real.logb 2 (Fintype.card Z)) := by
        interval_cases (Fintype.card Z) <;> simp
      exact ⟨this, by push_cast; linarith⟩
  obtain ⟨hlx0, hlx1⟩ := hlx
  nlinarith

end Valiant
end Dev

theorem chk_lemma_3_7 :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Type) [Fintype Z] (f : Z → Bool) (F : Set (Z → Bool)) (ε : ℝ) (d : ℕ)
      (ι : Type) [Fintype ι] (w : ι → ℝ) (H : ι → Formula F),
      0 < ε → ε ≤ 1 / 2 → w ∈ stdSimplex ℝ ι → (∀ i, (H i).depth ≤ d) →
      (∀ z, 1 / 2 + ε ≤ mass w {i | (H i).eval (fun l => l.1) z = f z}) →
      ∃ Hstar : Formula F,
        (Hstar.depth : ℝ) ≤
          d + C * (Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (Fintype.card Z))) ∧
        ∀ z, Hstar.eval (fun l => l.1) z = f z := by
  refine ⟨30, by norm_num, ?_⟩
  intro Z _ f F ε d ι _ w H hε hε2 hw hd hmass
  exact Dev.Valiant.main Z f F ε d ι w H hε hε2 hw hd hmass

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_lemma_3_7 := @OneOfManyCC.chk_lemma_3_7
