-- Prove2me | solution 1 for Helfgott.Farc_eq_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T21:50:14.437951+00:00
-- url     : https://prove2.me/submissions/b9bc3439-6af8-435c-b6bf-d92d9ed7a672

-- OpenAI Codex for Barry Zhou. The character expansion for arbitrary coprime support.
import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Theorems.hex_bf.hex_e0.Thm_Helfgott_norm_sq_gaussSum_book

noncomputable section
namespace ArcParseval
open Helfgott Finset
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

/-- Characters vanish away from units, so this transform only sees reduced residues. -/
private def transform (f : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑ b : ZMod q, ψ b * f b

private lemma recover (f : ZMod q → ℂ) (b : ZMod q) (hb : IsUnit b) :
    ∑ ψ : DirichletCharacter ℂ q, transform f ψ * conj (ψ b) =
      (q.totient : ℂ) * f b := by
  have hconj (ψ : DirichletCharacter ℂ q) : conj (ψ b) = ψ b⁻¹ := by
    change star (ψ b) = _
    rw [MulChar.star_apply', MulChar.inv_apply]
    obtain ⟨u,rfl⟩ := hb
    rw [Ring.inverse_unit, ZMod.inv_coe_unit]
  unfold transform
  simp_rw [sum_mul, hconj]
  rw [sum_comm]
  calc
    _ = ∑ c : ZMod q, (∑ ψ : DirichletCharacter ℂ q, ψ b⁻¹ * ψ c) * f c := by
      refine sum_congr rfl fun c _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun ψ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm
    _ = _ := by simp [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb]

/-- Finite Plancherel on the multiplicative group, without normalizing the transform. -/
private lemma parseval (f : ZMod q → ℂ) :
    (∑ ψ : DirichletCharacter ℂ q, ‖transform f ψ‖ ^ 2) =
      (q.totient : ℝ) * ∑ b ∈ univ.filter IsUnit, ‖f b‖ ^ 2 := by
  have hs (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc (ψ : DirichletCharacter ℂ q) :
      conj (transform f ψ) = ∑ b : ZMod q, conj (ψ b) * conj (f b) := by
    simp only [transform,map_sum,map_mul]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hs]
  calc
    _ = ∑ ψ : DirichletCharacter ℂ q, ∑ b : ZMod q,
        transform f ψ * conj (ψ b) * conj (f b) := by
      simp_rw [hc, mul_sum, mul_assoc]
    _ = ∑ b : ZMod q, (∑ ψ : DirichletCharacter ℂ q, transform f ψ * conj (ψ b)) *
        conj (f b) := by
      simp_rw [sum_mul]
      exact sum_comm
    _ = _ := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : IsUnit b
      · rw [if_pos hb, recover f b hb, mul_assoc]
      · simp [hb, MulChar.map_nonunit _ hb]

private def point (β : ℝ) (b : ZMod q) : AddCircle (1 : ℝ) :=
  (((b.val : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))

private lemma phase (β : ℝ) (n : ℕ) (b : ZMod q) :
    fourier (n : ℤ) (point β b) =
      ZMod.stdAddChar ((n : ZMod q) * b) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β)) := by
  have he : ZMod.stdAddChar ((n : ZMod q) * b) =
      Complex.exp (2 * Real.pi * Complex.I * ((n * b.val : ℕ) : ℂ) / q) := by
    rw [ZMod.stdAddChar_apply, ← ZMod.toCircle_natCast (N := q) (n * b.val),
      Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [point, fourier_coe_apply, he, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Absolute convergence permits summing over residues first. The support
hypothesis lets us shift the Gauss sum by each index, even for imprimitive characters. -/
private lemma coefficient {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) (ψ : DirichletCharacter ℂ q) :
    transform (fun b : ZMod q => expSum a (point β b)) ψ =
      Schar ψ⁻¹ a β * gaussSum ψ ZMod.stdAddChar := by
  let g (b : ZMod q) (n : ℕ) := ψ b * (a n * fourier (n : ℤ) (point β b))
  have hg (b : ZMod q) (_ : b ∈ univ) : Summable (g b) := by
    have hs : Summable (fun n => a n * fourier (n : ℤ) (point β b)) := by
      apply Summable.of_norm
      simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      exact ha
    exact hs.mul_left (ψ b)
  calc
    _ = ∑ b : ZMod q, ∑' n : ℕ, g b n := by simp only [transform, expSum, g, tsum_mul_left]
    _ = ∑' n : ℕ, ∑ b : ZMod q, g b n := (Summable.tsum_finsetSum hg).symm
    _ = _ := by
      rw [Schar, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      by_cases hn : a n = 0
      · simp [g,hn]
      have hu := (ZMod.isUnit_iff_coprime n q).mpr (hcop n hn)
      have hshift : (∑ b : ZMod q, ψ b * ZMod.stdAddChar ((n : ZMod q) * b)) =
          ψ⁻¹ (n : ZMod q) * gaussSum ψ ZMod.stdAddChar := by
        simpa only [gaussSum, AddChar.mulShift_apply, hu.unit_spec] using
          gaussSum_mulShift_eq ψ ZMod.stdAddChar hu.unit
      calc
        _ = (∑ b : ZMod q, ψ b * ZMod.stdAddChar ((n : ZMod q) * b)) *
            (a n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β))) := by
          rw [sum_mul]
          refine sum_congr rfl fun b _ => ?_
          unfold g
          rw [phase]
          ring
        _ = _ := by rw [hshift]; ring

theorem energy {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    (∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) =
      ∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹ a β‖ ^ 2 *
        (‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ)) := by
  let f (b : ZMod q) := expSum a (point β b)
  have he : (∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) =
      ∑ c ∈ univ.filter IsUnit, ‖f c‖ ^ 2 := by
    refine sum_bij (fun b _ => (b : ZMod q)) ?_ ?_ ?_ ?_
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime b q).mpr (mem_filter.mp hb).2⟩
    · intro b hb c hc h
      have hh := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hc).1)] at hh
    · intro c hc
      refine ⟨c.val,mem_filter.mpr ⟨mem_range.mpr c.val_lt,?_⟩,c.natCast_zmod_val⟩
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact (mem_filter.mp hc).2
    · intro b hb
      simp only [f,point,ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)]
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [he]
  apply mul_left_cancel₀ ht.ne'
  rw [← parseval, mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  unfold f
  rw [coefficient ha hcop, norm_mul, mul_pow]
  field_simp

end ArcParseval
end

noncomputable section
namespace ArcWeight
open Helfgott Finset

private def selected (m c : ℕ) : Finset ℕ :=
  (((Icc 1 m).filter (fun q => qt q ≤ m)).filter (fun q => c ∣ q)).filter
    (fun q => Squarefree (q / c) ∧ Nat.Coprime (q / c) c)

private def base (m c : ℕ) : Finset ℕ :=
  ((Icc 1 ⌊(m:ℝ) / qt c⌋₊).filter (fun r => r.Coprime (qt c))).filter Squarefree

-- Separating the factor 2 makes the remaining multiplier odd for either parity of c.
private lemma mem_base (m c r : ℕ) (hc : 0 < c) :
    r ∈ base m c ↔ 0 < r ∧ qt c * r ≤ m ∧ Odd r ∧ Squarefree r ∧ r.Coprime c := by
  have hqt : 0 < qt c := by unfold qt; split <;> omega
  have hdiv : r ≤ ⌊(m:ℝ) / qt c⌋₊ ↔ qt c * r ≤ m := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity), mul_comm]
    norm_cast
  have hcop : r.Coprime (qt c) ↔ Odd r ∧ r.Coprime c := by
    unfold qt
    split_ifs with he
    · exact ⟨fun h => ⟨(h.of_dvd_right he.two_dvd).odd_of_right, h⟩, fun h => h.2⟩
    · rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right]
  simp only [base, mem_filter, mem_Icc, hdiv, hcop, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  tauto

private lemma mem_selected (m c r : ℕ) (hc : 0 < c) :
    c*r ∈ selected m c ↔ 0 < r ∧ qt (c*r) ≤ m ∧ Squarefree r ∧ r.Coprime c := by
  have hle : c*r ≤ qt (c*r) := by unfold qt; split <;> omega
  simp only [selected, mem_filter, mem_Icc, Nat.mul_div_cancel_left _ hc, dvd_mul_right,
    and_true]
  constructor
  · rintro ⟨⟨⟨h, _⟩, hu⟩, hs⟩
    exact ⟨Nat.pos_of_mul_pos_left h, hu, hs⟩
  · rintro ⟨h, hu, hs⟩
    exact ⟨⟨⟨Nat.mul_pos hc h, hle.trans hu⟩, hu⟩, hs⟩

private lemma mem_odd (m c r : ℕ) (hc : 0 < c) (hr : Odd r) :
    c*r ∈ selected m c ↔ r ∈ base m c := by
  have he : qt (c*r) = qt c * r := by
    simp only [qt, Nat.even_mul, Nat.not_even_iff_odd.mpr hr, or_false]
    split <;> ring
  rw [mem_selected m c r hc, mem_base m c r hc, he, and_iff_right hr]

-- For an even squarefree multiplier 2r, both r and c must be odd.
private lemma mem_double (m c r : ℕ) (hc : 0 < c) :
    c*(2*r) ∈ selected m c ↔ ¬ Even c ∧ r ∈ base m c := by
  have he : qt (c*(2*r)) = 2*c*r := by
    have h : Even (c*(2*r)) := even_iff_two_dvd.mpr ⟨c*r, by ring⟩
    rw [qt, if_pos h]
    ring
  rw [mem_selected m c (2*r) hc, mem_base m c r hc, he, Nat.squarefree_mul_iff,
    Nat.coprime_mul_iff_left, Nat.coprime_two_left, Nat.coprime_two_left,
    Nat.mul_pos_iff_of_pos_left (by decide : 0 < 2)]
  by_cases h : Even c
  · simp [h, Nat.not_odd_iff_even.mpr h]
  · simp only [qt, h, Nat.not_even_iff_odd.mp h, Nat.squarefree_two]
    tauto

private def extra (m c : ℕ) :=
  if Even c then (∅ : Finset ℕ) else (base m c).image (fun r => c*(2*r))

private lemma split_selected (m c : ℕ) (hc : 0 < c) :
    selected m c = (base m c).image (fun r => c*r) ∪ extra m c := by
  ext q
  rw [mem_union]
  constructor
  · intro hq
    have h : c ∣ q := (mem_filter.mp (mem_filter.mp hq).1).2
    obtain ⟨r, rfl⟩ := h
    by_cases hr : Even r
    · obtain ⟨r, rfl⟩ := hr.two_dvd
      obtain ⟨hodd, hb⟩ := (mem_double m c r hc).mp hq
      right
      rw [extra, if_neg hodd]
      exact mem_image.mpr ⟨r, hb, rfl⟩
    · exact Or.inl (mem_image.mpr ⟨r, (mem_odd m c r hc (Nat.not_even_iff_odd.mp hr)).mp hq, rfl⟩)
  · rintro (h | h)
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      exact (mem_odd m c r hc ((mem_base m c r hc).mp hr).2.2.1).mpr hr
    · unfold extra at h
      split_ifs at h with he
      · exact False.elim (notMem_empty q h)
      · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
        exact (mem_double m c r hc).mpr ⟨he, hr⟩

private lemma disjoint_extra (m c : ℕ) (hc : 0 < c) :
    Disjoint ((base m c).image (fun r => c*r)) (extra m c) := by
  unfold extra
  split_ifs
  · exact disjoint_empty_right _
  refine disjoint_left.mpr fun q h₁ h₂ => ?_
  obtain ⟨r, hr, rfl⟩ := mem_image.mp h₁
  obtain ⟨s, _, he⟩ := mem_image.mp h₂
  have hodd := ((mem_base m c r hc).mp hr).2.2.1
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
    ⟨s, (Nat.eq_of_mul_eq_mul_left hc he).symm⟩)

private lemma base_sum (m c : ℕ) :
    ∑ r ∈ base m c, 1 / (r.totient : ℝ) = Gq (qt c) ((m:ℝ) / qt c) := by
  rw [base, sum_filter, Gq]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : Squarefree r
  · have he : (ArithmeticFunction.moebius r : ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr
    rw [if_pos hr, he]
  · simp [hr, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hr]

theorem weights (m c : ℕ) (hc : 0 < c) :
    (∑ q ∈ (Icc 1 m).filter (fun q => qt q ≤ m),
      (if c ∣ q then wq q c / (q.totient : ℝ) else 0)) =
      (c:ℝ) / c.totient * (kap c * Gq (qt c) ((m:ℝ) / qt c)) := by
  have h₀ :
      (∑ q ∈ (Icc 1 m).filter (fun q => qt q ≤ m),
        (if c ∣ q then wq q c / (q.totient : ℝ) else 0)) =
      ∑ q ∈ selected m c, (c:ℝ) / q.totient := by
    rw [← sum_filter]
    conv_rhs => rw [selected, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    unfold wq
    split_ifs <;> simp
  have h₁ : (∑ q ∈ (base m c).image (fun r => c*r), (c:ℝ) / q.totient) =
      (c:ℝ) / c.totient * Gq (qt c) ((m:ℝ) / qt c) := by
    rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h), ← base_sum, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hrc := ((mem_base m c r hc).mp hr).2.2.2.2
    rw [Nat.totient_mul hrc.symm, Nat.cast_mul]
    ring
  rw [h₀, split_selected m c hc, sum_union (disjoint_extra m c hc), h₁, kap, extra]
  split_ifs with he
  · rw [sum_empty, add_zero, one_mul]
  have h₂ : (∑ q ∈ (base m c).image (fun r => c*(2*r)), (c:ℝ) / q.totient) =
      (c:ℝ) / c.totient * Gq (qt c) ((m:ℝ) / qt c) := by
    rw [sum_image (fun _ _ _ _ h =>
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.eq_of_mul_eq_mul_left hc h)),
      ← base_sum, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨_, _, ho, _, hrc⟩ := (mem_base m c r hc).mp hr
    have hcop : c.Coprime (2*r) := Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.not_even_iff_odd.mp he).coprime_two_right, hrc.symm⟩
    rw [Nat.totient_mul hcop, Nat.totient_mul ho.coprime_two_left, Nat.totient_two, one_mul,
      Nat.cast_mul]
    ring
  rw [h₂]
  ring

end ArcWeight
end

namespace ArcLift
open Finset DirichletCharacter Helfgott

private lemma same_series {q L : ℕ} (h : q ∣ L) (ψ : DirichletCharacter ℂ q)
    {a : ℕ → ℂ} (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) (β : ℝ) :
    Schar (changeLevel h ψ)⁻¹ a β = Schar ψ⁻¹ a β := by
  rw [← map_inv]
  unfold Schar
  refine tsum_congr fun n => ?_
  by_cases hn : a n = 0
  · simp [hn]
  have hc := Nat.isCoprime_iff_coprime.mpr (hcop n hn)
  have hh := changeLevel_eq_cast_of_dvd' ψ⁻¹ h hc
  simp only [Int.cast_natCast] at hh
  rw [hh]

-- Induction to level L inserts exactly the characters whose conductors divide q.
private lemma lift_sum {q L : ℕ} [NeZero q] [NeZero L] (h : q ∣ L)
    {a : ℕ → ℂ} (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) (β : ℝ) :
    (∑ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹ a β‖ ^ 2 *
       (‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 / (q.totient : ℝ))) =
    ∑ Ψ : DirichletCharacter ℂ L, ‖Schar Ψ⁻¹ a β‖ ^ 2 *
       (if Ψ.conductor ∣ q then wq q Ψ.conductor / (q.totient : ℝ) else 0) := by
  classical
  have hset : (univ.filter (fun Ψ : DirichletCharacter ℂ L => Ψ.conductor ∣ q)) =
      univ.image (changeLevel (R := ℂ) h) := by
    ext Ψ
    simp only [mem_filter,mem_univ,true_and,mem_image,← mem_conductorSet_iff_conductor_dvd Ψ h]
    constructor
    · rintro ⟨hd,ψ,rfl⟩
      exact ⟨ψ,rfl⟩
    · rintro ⟨ψ,rfl⟩
      exact ⟨h,ψ,rfl⟩
  simp_rw [mul_ite_zero]
  rw [← sum_filter,hset,sum_image (changeLevel_injective h).injOn]
  refine sum_congr rfl fun ψ _ => ?_
  rw [same_series h ψ hcop,conductor_changeLevel,norm_sq_gaussSum_book]
  rfl

-- The strict inequality in mR keeps a point on the boundary out of the sum.
lemma active {δ₀ R x β : ℝ} (hx : 0 < x) :
    (Qset R).filter (fun q => |β| < wrad δ₀ R x q) =
    (Icc 1 (mR δ₀ R x β)).filter (fun q => qt q ≤ mR δ₀ R x β) := by
  ext q
  have hq : q ≤ qt q := by unfold qt; split <;> omega
  let p (i : ℕ) := (i:ℝ)*|β| * x < δ₀*R
  let : DecidablePred p := fun n => inferInstanceAs (Decidable ((n:ℝ)*|β| * x < δ₀*R))
  let m := mR δ₀ R x β
  have hm : m ≤ ⌊2*R⌋₊ := Nat.findGreatest_le (P:=p) _
  have ht {k : ℕ} (hk : 0 < k) : k ≤ m ↔ (k:ℝ) ≤ 2*R ∧ p k := by
    constructor
    · intro h
      have hmk := Nat.findGreatest_of_ne_zero (P:=p) (n:=⌊2*R⌋₊) (m:=m) rfl (by omega)
      refine ⟨(Nat.le_floor_iff' hk.ne').mp (h.trans hm),?_⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (k:ℝ) ≤ m) (abs_nonneg β)) hx.le) hmk
    · rintro ⟨h,hp⟩
      exact Nat.le_findGreatest (P:=p) (Nat.le_floor h) hp
  simp only [Qset,mem_filter,mem_Icc]
  by_cases h : 1 ≤ q
  · have hq0 : 0 < qt q := h.trans hq
    have ht' : |β| < wrad δ₀ R x q ↔ p (qt q) := by
      unfold wrad p
      rw [lt_div_iff₀ (by positivity),← mul_assoc,mul_comm |β|]
    rw [ht',ht hq0]
    constructor
    · rintro ⟨⟨⟨_,_⟩,h1⟩,h2⟩
      exact ⟨⟨h,hq.trans ((ht hq0).mpr ⟨h1,h2⟩)⟩,h1,h2⟩
    · rintro ⟨⟨_,h1⟩,h2,h3⟩
      exact ⟨⟨⟨h,h1.trans hm⟩,h2⟩,h3⟩
  · simp [h]

end ArcLift

open Helfgott Finset

theorem solution {L : ℕ} [NeZero L] {a : ℕ → ℂ} {δ₀ R x β : ℝ} (hx : 0 < x)
    (hqL : ∀ q ∈ Qset R, q ∣ L) (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) :
    Farc a δ₀ R x β = ∑ Ψ : DirichletCharacter ℂ L, ‖Schar Ψ⁻¹ a β‖ ^ 2 *
      (Ψ.conductor / Ψ.conductor.totient *
        (kap Ψ.conductor * Gq (qt Ψ.conductor) ((mR δ₀ R x β : ℕ) / qt Ψ.conductor))) := by
  unfold Farc
  rw [← sum_filter]
  calc
    _ = ∑ q ∈ (Qset R).filter (fun q => |β| < wrad δ₀ R x q),
        ∑ Ψ : DirichletCharacter ℂ L, ‖Schar Ψ⁻¹ a β‖ ^ 2 *
         (if Ψ.conductor ∣ q then wq q Ψ.conductor / (q.totient : ℝ) else 0) := by
      refine sum_congr rfl fun q hq => ?_
      have h := hqL q (mem_filter.mp hq).1
      let : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne L) h⟩
      rw [ArcParseval.energy ha (fun n hn => (hcop n hn).of_dvd_right h),ArcLift.lift_sum h hcop]
    _ = _ := by
      rw [ArcLift.active hx,sum_comm]
      refine sum_congr rfl fun Ψ _ => ?_
      rw [← mul_sum,ArcWeight.weights _ _ (Nat.pos_of_ne_zero Ψ.conductor_ne_zero)]
