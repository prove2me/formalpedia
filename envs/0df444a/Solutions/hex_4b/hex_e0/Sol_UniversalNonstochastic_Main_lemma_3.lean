-- Prove2me | solution 1 for UniversalNonstochastic.Main.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:27.511524+00:00
-- url     : https://prove2.me/submissions/44c804b2-9b14-4dd3-9b5f-16c13fa6be02

import Mathlib
import Definitions.hex_61.hex_9e.Def_UniversalNonstochastic_Main_UniversalMeasure
import Definitions.hex_bc.hex_bf.Def_UniversalNonstochastic_Main_Complexity
import Definitions.hex_f0.hex_76.Def_UniversalNonstochastic_Main_Stochasticity
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
def bval : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0
theorem bval_cons (b : Bool) (l : List Bool) : bval (b :: l) = 2 * bval l + (if b then 1 else 0) := rfl
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih =>
    rw [bval_cons, List.length_cons, pow_succ]
    split_ifs <;> omega
theorem exists_bits (s d : ℕ) (h : d < 2 ^ s) : ∃ l : List Bool, l.length = s ∧ bval l = d := by
  induction s generalizing d with
  | zero => exact ⟨[], rfl, by simp at h; simp [bval, h]⟩
  | succ s ih =>
    obtain ⟨l, hl, hv⟩ := ih (d / 2) (by rw [pow_succ] at h; omega)
    refine ⟨(d % 2 == 1) :: l, by simp [hl], ?_⟩
    rw [bval_cons, hv]
    rcases Nat.mod_two_eq_zero_or_one d with h2 | h2 <;> simp [h2] <;> omega
theorem primrec_bval : Primrec bval := by
  have h : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => 2 * p.2 + (if p.1 then 1 else 0)) := by
    refine Primrec₂.mk ?_
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) ?_
    exact Primrec.ite (PrimrecPred.of_eq (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)) (by simp))
      (Primrec.const 1) (Primrec.const 0)
  have := Primrec.list_foldr (f := fun l : List Bool => l) (g := fun _ => (0 : ℕ)) Primrec.id (Primrec.const 0) h
  exact this.of_eq (fun l => rfl)
theorem primrec_log2 : Primrec (fun n : ℕ => Nat.log 2 n) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hrel : PrimrecRel (fun (n k : ℕ) => 2 ^ k ≤ n) :=
    Primrec.nat_le.comp (hpow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  have h2 := Primrec.nat_findGreatest (f := fun n : ℕ => n) Primrec.id hrel
  refine h2.of_eq (fun n => ?_)
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Nat.log_lt_self 2 hn.ne').le
  · intro h0
    have hn : n ≠ 0 := by intro hn; subst hn; simp at h0
    exact Nat.pow_log_le_self 2 hn
  · intro k hk _ hle
    have hn : n ≠ 0 := by intro hn; subst hn; simp at hle
    have := (Nat.le_log_iff_pow_le (by norm_num) hn).2 hle
    omega
def lenOf (y : ℕ) : ℕ := ((Encodable.decode y : Option (List ℕ)).map List.length).getD 0
theorem primrec_lenOf : Primrec lenOf := by
  unfold lenOf
  exact Primrec.option_getD.comp (Primrec.option_map Primrec.decode (Primrec.list_length.comp Primrec.snd).to₂)
    (Primrec.const 0)
theorem lenOf_setCode (Ω : Finset ℕ+) : lenOf (setCode Ω) = Ω.card := by
  simp [lenOf, setCode, Finset.length_sort]
def sortedList (Ω : Finset ℕ+) : List ℕ := (Ω.sort (· ≤ ·)).map fun a : ℕ+ => (a : ℕ)
theorem setCode_eq (Ω : Finset ℕ+) : setCode Ω = Encodable.encode (sortedList Ω) := rfl
theorem sortedList_length (Ω : Finset ℕ+) : (sortedList Ω).length = Ω.card := by
  simp [sortedList, Finset.length_sort]
theorem exists_idx (Ω : Finset ℕ+) (ω : ℕ+) (h : ω ∈ Ω) :
    ∃ i, i < Ω.card ∧ (sortedList Ω)[i]? = some (ω : ℕ) := by
  have hm : ω ∈ Ω.sort (· ≤ ·) := (Finset.mem_sort _).2 h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  refine ⟨i, ?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.1 hi).1
    simpa [Finset.length_sort] using this
  · simp [sortedList, hi]
theorem setCode_singleton (ω : ℕ+) : setCode {ω} = Encodable.encode ([(ω : ℕ)] : List ℕ) := by
  simp [setCode, Finset.sort_singleton]
theorem descLen_le_length {D : Decoder} {x y : ℕ} {p : List Bool} (h : x ∈ D (p, y)) :
    descLen D x y ≤ (p.length : ℕ∞) := by
  exact iInf₂_le p h
theorem exists_of_descLen_ne_top {D : Decoder} {x y : ℕ} (h : descLen D x y ≠ ⊤) :
    ∃ p, x ∈ D (p, y) ∧ (p.length : ℕ∞) = descLen D x y := by
  obtain ⟨p, hp⟩ := ENat.exists_eq_iInf (fun p : List Bool => ⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞))
  by_cases hx : x ∈ D (p, y)
  · refine ⟨p, hx, ?_⟩
    have : (⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞)) = p.length := by simp [hx]
    rw [← this, hp]; rfl
  · exfalso; apply h
    have : (⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞)) = ⊤ := by simp [hx]
    rw [this] at hp
    unfold descLen; rw [← hp]
theorem exists_of_descLen_le {D : Decoder} {x y : ℕ} {n : ℕ} (h : descLen D x y ≤ (n : ℕ∞)) :
    ∃ p, x ∈ D (p, y) ∧ p.length ≤ n := by
  have hne : descLen D x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp, hl⟩ := exists_of_descLen_ne_top hne
  exact ⟨p, hp, by rw [← hl] at h; exact_mod_cast h⟩
theorem w_nonneg (m : UniversalSemimeasure) (n : ℕ+) : 0 ≤ m.w n := m.isSemimeasure.1 n
theorem summable_indicator (m : UniversalSemimeasure) (A : Set ℕ+) : Summable (A.indicator m.w) := by
  refine summable_of_sum_le (c := 1) (fun n => Set.indicator_nonneg (fun i _ => w_nonneg m i) n) (fun u => ?_)
  calc ∑ x ∈ u, A.indicator m.w x ≤ ∑ x ∈ u, m.w x :=
        Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => w_nonneg m j) i)
    _ ≤ 1 := m.isSemimeasure.2 u
theorem mass_nonneg (m : UniversalSemimeasure) (A : Set ℕ+) : 0 ≤ mass m A := by
  exact tsum_nonneg (fun n => Set.indicator_nonneg (fun i _ => w_nonneg m i) n)
theorem mass_mono (m : UniversalSemimeasure) {A B : Set ℕ+} (h : A ⊆ B) : mass m A ≤ mass m B := by
  exact Summable.tsum_le_tsum (fun n => Set.indicator_le_indicator_of_subset h (fun i => w_nonneg m i) n)
    (summable_indicator m A) (summable_indicator m B)
theorem mass_le_one (m : UniversalSemimeasure) (A : Set ℕ+) : mass m A ≤ 1 := by
  refine (summable_indicator m A).tsum_le_of_sum_le (fun u => ?_)
  calc ∑ x ∈ u, A.indicator m.w x ≤ ∑ x ∈ u, m.w x :=
        Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => w_nonneg m j) i)
    _ ≤ 1 := m.isSemimeasure.2 u
theorem sum_le_mass (m : UniversalSemimeasure) (A : Set ℕ+) (s : Finset ℕ+) (hs : ∀ i ∈ s, i ∈ A) :
    ∑ i ∈ s, m.w i ≤ mass m A := by
  have : ∑ i ∈ s, m.w i = ∑ i ∈ s, A.indicator m.w i :=
    Finset.sum_congr rfl (fun i hi => (Set.indicator_of_mem (hs i hi) _).symm)
  rw [this]
  exact (summable_indicator m A).sum_le_tsum s (fun i _ => Set.indicator_nonneg (fun j _ => w_nonneg m j) i)
theorem mass_le_of_sum_le (m : UniversalSemimeasure) (A : Set ℕ+) (C : ℝ)
    (h : ∀ s : Finset ℕ+, (∀ i ∈ s, i ∈ A) → ∑ i ∈ s, m.w i ≤ C) : mass m A ≤ C := by
  classical
  refine (summable_indicator m A).tsum_le_of_sum_le (fun u => ?_)
  have : ∑ x ∈ u, A.indicator m.w x = ∑ x ∈ u.filter (· ∈ A), m.w x := by
    rw [Finset.sum_filter]; rfl
  rw [this]
  exact h _ (fun i hi => (Finset.mem_filter.1 hi).2)
theorem tail_antitone (m : UniversalSemimeasure) : Antitone (tail m) := by
  intro a b hab
  exact mass_mono m (fun n (hn : b < ((n : ℕ) : ℝ)) => show a < ((n : ℕ) : ℝ) from lt_of_le_of_lt hab hn)
theorem tail_eq_mass (m : UniversalSemimeasure) (t : ℕ) :
    tail m (t : ℝ) = mass m {n : ℕ+ | t < (n : ℕ)} := by
  unfold tail
  congr 1
  ext n
  simp
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
open Encodable
namespace UniversalNonstochastic.Main
namespace UNAux
theorem comp_primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem int_encode_ofNat (n : ℕ) : encode ((n : ℤ)) = 2 * n := by
  show Equiv.intEquivNat (n : ℤ) = 2 * n
  rfl
theorem int_encode_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  show Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rfl
theorem comp_pnat_encode (n : ℕ+) : encode n = (n : ℕ) - 1 := by
  show Equiv.pnatEquivNat n = (n : ℕ) - 1
  simp [Equiv.pnatEquivNat, PNat.natPred]
def mulPowEnc (E k : ℕ) : ℕ :=
  if E % 2 = 0 then 2 * (E / 2 * 2 ^ k) else 2 * ((E / 2 + 1) * 2 ^ k - 1) + 1
theorem encode_mul_pow (z : ℤ) (k : ℕ) : encode (z * 2 ^ k) = mulPowEnc (encode z) k := by
  rcases z with n | n
  · have : (Int.ofNat n * 2 ^ k : ℤ) = ((n * 2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [this, int_encode_ofNat]
    show _ = mulPowEnc (encode ((n:ℤ))) k
    rw [int_encode_ofNat]; simp [mulPowEnc]
  · have hp : 1 ≤ (n + 1) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (Int.negSucc n * 2 ^ k : ℤ) = Int.negSucc ((n + 1) * 2 ^ k - 1) := by
      rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast [Nat.cast_sub hp]; ring
    rw [this, int_encode_negSucc, int_encode_negSucc]
    have h2 : (2 * n + 1) / 2 = n := by omega
    have h3 : (2 * n + 1) % 2 = 1 := by omega
    simp [mulPowEnc, h2, h3]
theorem primrec_mulPowEnc : Primrec₂ mulPowEnc := by
  unfold mulPowEnc
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)) ?_ ?_
  · exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)) (comp_primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
  · exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))) (comp_primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 1)))
theorem primrec_int_mul_pow : Primrec (fun p : ℤ × ℕ => p.1 * 2 ^ p.2) := by
  refine Primrec.encode_iff.1 ?_
  refine (primrec_mulPowEnc.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).of_eq ?_
  intro p; rw [encode_mul_pow]
theorem primrecPred_int_lt_nat : PrimrecPred (fun p : ℤ × ℕ => p.1 < (p.2 : ℤ)) := by
  have h : PrimrecPred (fun p : ℤ × ℕ => encode p.1 % 2 = 1 ∨ encode p.1 / 2 < p.2) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 1)).or
      (Primrec.nat_lt.comp (Primrec.nat_div.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) Primrec.snd)
  refine h.of_eq ?_
  rintro ⟨z, n⟩
  rcases z with a | a
  · show encode ((a:ℤ)) % 2 = 1 ∨ encode ((a:ℤ)) / 2 < n ↔ (a:ℤ) < (n:ℤ)
    rw [int_encode_ofNat]; omega
  · rw [int_encode_negSucc]; simp only
    constructor
    · intro _; have := Int.negSucc_lt_zero a; omega
    · intro _; left; omega
theorem comp_primrec_pnat_val : Primrec (fun n : ℕ+ => (n : ℕ)) := by
  refine (Primrec.succ.comp Primrec.encode).of_eq ?_
  intro n; rw [comp_pnat_encode]; have := n.pos; omega
theorem REPred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} (hp : REPred p)
    {f : α → β} (hf : Computable f) : REPred (fun a => p (f a)) := by
  unfold REPred at *
  exact hp.comp hf
theorem computable_int_mul_pow : Computable (fun p : ℤ × ℕ => p.1 * 2 ^ p.2) :=
  primrec_int_mul_pow.to_comp
theorem computablePred_int_lt_nat : ComputablePred (fun p : ℤ × ℕ => p.1 < (p.2 : ℤ)) :=
  primrecPred_int_lt_nat.computablePred
theorem ratVal_mul_pow_lt_iff (a : ℤ) (b k : ℕ) (M : ℝ) :
    ratVal (a * 2 ^ k, b) < M ↔ ratVal (a, b) < M * (1 / 2 : ℝ) ^ k := by
  unfold ratVal
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, one_div, inv_pow]
  rw [div_lt_iff₀ hb, div_lt_iff₀ hb, ← div_eq_mul_inv, div_mul_eq_mul_div, lt_div_iff₀ hk]
theorem transfer (m : UniversalSemimeasure) (h : ℕ+ → ℕ+) (e : ℕ+ → ℕ)
    (hh : Computable h) (he : Computable e)
    (hfib : ∀ (k : ℕ+) (s : Finset ℕ+), ∑ i ∈ s.filter (fun i => h i = k), (1 / 2 : ℝ) ^ (e i) ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a * (m.w (h i) * (1 / 2 : ℝ) ^ (e i)) ≤ m.w i := by
  have hsemi : IsSemimeasure (fun i => m.w (h i) * (1 / 2 : ℝ) ^ (e i)) := by
    refine ⟨fun n => mul_nonneg (w_nonneg m _) (by positivity), fun s => ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := s.image h)
      (fun i hi => Finset.mem_image_of_mem h hi)]
    calc ∑ k ∈ s.image h, ∑ i ∈ s with h i = k, m.w (h i) * (1 / 2 : ℝ) ^ (e i)
        = ∑ k ∈ s.image h, m.w k * ∑ i ∈ s with h i = k, (1 / 2 : ℝ) ^ (e i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.1 hi).2]
      _ ≤ ∑ k ∈ s.image h, m.w k := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc m.w k * _ ≤ m.w k * 1 := mul_le_mul_of_nonneg_left (hfib k s) (w_nonneg m k)
            _ = m.w k := mul_one _
      _ ≤ 1 := m.isSemimeasure.2 _
  have hlsc : IsLowerSemicomputable (fun i => m.w (h i) * (1 / 2 : ℝ) ^ (e i)) := by
    unfold IsLowerSemicomputable
    have hf : Computable (fun p : ℕ+ × (ℤ × ℕ) => (h p.1, (p.2.1 * 2 ^ (e p.1), p.2.2))) :=
      (hh.comp Computable.fst).pair
        ((computable_int_mul_pow.comp ((Computable.fst.comp Computable.snd).pair
          (he.comp Computable.fst))).pair (Computable.snd.comp Computable.snd))
    refine (REPred_comp m.lowerSemicomputable hf).of_eq ?_
    rintro ⟨i, a, b⟩
    exact ratVal_mul_pow_lt_iff a b (e i) (m.w (h i))
  exact m.universal _ hsemi hlsc
theorem sum_half_pow_pnat_le (s : Finset ℕ+) : ∑ i ∈ s, (1 / 2 : ℝ) ^ (i : ℕ) ≤ 1 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ s, (i : ℕ) < N + 1 :=
    ⟨∑ i ∈ s, (i : ℕ), fun i hi => Nat.lt_succ_of_le (Finset.single_le_sum (by simp) hi)⟩
  have hinj : Set.InjOn (fun i : ℕ+ => (i : ℕ)) s := fun a _ b _ hab => PNat.coe_injective hab
  rw [← Finset.sum_image (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) hinj]
  calc ∑ n ∈ s.image (fun i : ℕ+ => (i : ℕ)), (1 / 2 : ℝ) ^ n
      ≤ ∑ n ∈ Finset.Ico 1 (N + 1), (1 / 2 : ℝ) ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
        exact Finset.mem_Ico.2 ⟨i.pos, hN i hi⟩
    _ = ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
    _ = (1 / 2) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_; ring
    _ ≤ (1 / 2) * 2 := by
        gcongr; exact sum_geometric_two_le N
    _ = 1 := by norm_num
theorem w_pos (m : UniversalSemimeasure) (n : ℕ+) : 0 < m.w n := by
  have hsemi : IsSemimeasure (fun i : ℕ+ => (1 / 2 : ℝ) ^ (i : ℕ)) :=
    ⟨fun _ => by positivity, sum_half_pow_pnat_le⟩
  have hlsc : IsLowerSemicomputable (fun i : ℕ+ => (1 / 2 : ℝ) ^ (i : ℕ)) := by
    unfold IsLowerSemicomputable
    have hf : Computable (fun p : ℕ+ × (ℤ × ℕ) => (p.2.1 * 2 ^ (p.1 : ℕ), p.2.2 + 1)) :=
      (computable_int_mul_pow.comp ((Computable.fst.comp Computable.snd).pair
          (comp_primrec_pnat_val.to_comp.comp Computable.fst))).pair
        (Computable.succ.comp (Computable.snd.comp Computable.snd))
    refine (REPred_comp computablePred_int_lt_nat.to_re hf).of_eq ?_
    rintro ⟨i, a, b⟩
    simp only
    have := ratVal_mul_pow_lt_iff a b (i : ℕ) 1
    rw [one_mul] at this
    rw [← this]
    unfold ratVal
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hb, one_mul]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  obtain ⟨a, ha, hle⟩ := m.universal _ hsemi hlsc
  exact lt_of_lt_of_le (mul_pos ha (by positivity)) (hle n)
theorem tail_pos (m : UniversalSemimeasure) (t : ℝ) : 0 < tail m t := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hn : t < ((n : ℕ) : ℝ) := by
    show t < ((k + 1 : ℕ) : ℝ); push_cast; linarith
  unfold tail
  calc 0 < m.w n := w_pos m n
    _ = ∑ i ∈ ({n} : Finset ℕ+), m.w i := by simp
    _ ≤ _ := sum_le_mass m _ _ (by intro i hi; rw [Finset.mem_singleton.1 hi]; exact hn)
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
theorem kraft_aux (n : ℕ) : ∀ S : Finset (List Bool), (∀ p ∈ S, p.length ≤ n) →
    (∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) → ∑ p ∈ S, (1 / 2 : ℝ) ^ p.length ≤ 1 := by
  induction n with
  | zero =>
    intro S hlen _
    have hS : S ⊆ {[]} := by
      intro p hp; have := hlen p hp; simp at this; simp [this]
    calc ∑ p ∈ S, (1 / 2 : ℝ) ^ p.length ≤ ∑ p ∈ ({[]} : Finset (List Bool)), (1 / 2 : ℝ) ^ p.length :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | succ n ih =>
    intro S hlen hS
    by_cases h0 : [] ∈ S
    · have : S = {[]} := by
        ext p; constructor
        · intro hp; exact Finset.mem_singleton.2 (hS [] h0 p hp List.nil_prefix).symm
        · intro hp; rw [Finset.mem_singleton.1 hp]; exact h0
      subst this; simp
    · classical
      have hinj : ∀ b : Bool, Set.InjOn (List.cons b) (List.cons b ⁻¹' ↑S) :=
        fun b => (List.cons_injective).injOn
      let f : List Bool → ℝ := fun p => (1 / 2 : ℝ) ^ p.length
      have hsplit : ∑ p ∈ S, f p = ∑ p ∈ S, (if p.head? = some false then f p else 0) +
          ∑ p ∈ S, (if p.head? = some true then f p else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rcases p with _ | ⟨b, q⟩
        · exact absurd hp h0
        · cases b <;> simp
      have hb : ∀ b : Bool, ∑ p ∈ S, (if p.head? = some b then f p else 0) =
          (1 / 2 : ℝ) * ∑ q ∈ S.preimage (List.cons b) (hinj b), f q := by
        intro b
        rw [← Finset.sum_preimage (List.cons b) S (hinj b) (fun p => if p.head? = some b then f p else 0)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          simp [f, pow_succ]
        · intro p _ hp
          rcases p with _ | ⟨b', q⟩
          · simp
          · have : b' ≠ b := fun h => hp ⟨q, by rw [h]⟩
            simp [this]
      have hle : ∀ b : Bool, ∑ q ∈ S.preimage (List.cons b) (hinj b), f q ≤ 1 := by
        intro b
        apply ih
        · intro q hq
          have := hlen _ (Finset.mem_preimage.1 hq); simp at this; omega
        · intro p hp q hq hpq
          have := hS _ (Finset.mem_preimage.1 hp) _ (Finset.mem_preimage.1 hq) (List.cons_prefix_cons.2 ⟨rfl, hpq⟩)
          exact List.cons_injective this
      show ∑ p ∈ S, f p ≤ 1
      rw [hsplit, hb false, hb true]
      linarith [hle false, hle true]
theorem kraft_finset (S : Finset (List Bool)) (hS : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    ∑ p ∈ S, (1 / 2 : ℝ) ^ p.length ≤ 1 := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ p ∈ S, p.length ≤ n :=
    ⟨S.sup List.length, fun p hp => Finset.le_sup (f := List.length) hp⟩
  exact kraft_aux n S hn hS
theorem kraft_K (U : OptimalPrefixDecoder) (y : ℕ) (I : Finset ℕ) (hI : ∀ x ∈ I, U.K x y ≠ ⊤) :
    ∑ x ∈ I, (1 / 2 : ℝ) ^ (U.K x y).toNat ≤ 1 := by
  classical
  have hc : ∀ x, ∃ p : List Bool, x ∈ I → (x ∈ U.dec (p, y) ∧ (p.length : ℕ∞) = U.K x y) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨p, hp⟩ := exists_of_descLen_ne_top (hI x hx)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose P hP using hc
  have h1 : ∑ x ∈ I, (1 / 2 : ℝ) ^ (U.K x y).toNat = ∑ x ∈ I, (1 / 2 : ℝ) ^ (P x).length := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← (hP x hx).2]; simp
  have hinj : Set.InjOn P I := by
    intro x hx x' hx' hxx
    have a := (hP x hx).1
    have b := (hP x' hx').1
    rw [hxx] at a
    exact Part.mem_unique a b
  rw [h1, ← Finset.sum_image (f := fun p : List Bool => (1 / 2 : ℝ) ^ p.length) hinj]
  apply kraft_finset
  intro p hp q hq hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hq
  exact U.prefixFree y _ _ (Part.dom_iff_mem.2 ⟨x, (hP x hx).1⟩) (Part.dom_iff_mem.2 ⟨x', (hP x' hx').1⟩) hpq
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
namespace Kern
theorem primrec_succPNat' : Primrec Nat.succPNat :=
  (Primrec.ofNat ℕ+).of_eq fun _ => rfl
theorem primrec_pval' : Primrec (fun n : ℕ+ => (n : ℕ)) :=
  (Primrec.succ.comp Primrec.encode).of_eq fun n => by
    show n.natPred + 1 = n
    exact PNat.natPred_add_one n
theorem primrec_pow' : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem one_le_log_add_two (x : ℕ) : 1 ≤ Nat.log 2 (x + 2) :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)
theorem level_sum (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico (2 ^ a) (2 ^ b), (1 / 2 : ℝ) ^ (Nat.log 2 i) = (b - a : ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) hab)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b)), ih]
    have : ∑ i ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)), (1 / 2 : ℝ) ^ (Nat.log 2 i) = 1 := by
      rw [Finset.sum_congr rfl (g := fun _ => (1/2:ℝ)^b)]
      · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : 2 ^ (b+1) - 2 ^ b = 2 ^ b := by rw [pow_succ]; omega
        rw [this]; push_cast; rw [one_div_pow]; field_simp
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Nat.log_eq_of_pow_le_of_lt_pow hi.1 hi.2]
    rw [this, Nat.succ_sub hab]; push_cast; ring
def Lf (n : ℕ) : ℕ := Nat.log 2 n
def hbf (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n + 2)
def lo (k : ℕ) : ℕ := 2 ^ (2 ^ k - 2)
def hi (k : ℕ) : ℕ := 2 ^ (2 ^ (k + 1) - 2)
theorem one_le_hbf (n : ℕ) : 1 ≤ hbf n := one_le_log_add_two _
theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
theorem hbf_eq_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    hbf n = k ↔ lo k ≤ n ∧ n < hi k := by
  unfold hbf lo hi
  rw [Nat.log_eq_iff (Or.inl (by omega))]
  have h1 := two_le_two_pow hk
  have h2 := two_le_two_pow (k := k + 1) (by omega)
  have hn0 : n ≠ 0 := by omega
  constructor
  · rintro ⟨a, b⟩
    refine ⟨(Nat.le_log_iff_pow_le (by norm_num) hn0).1 (by omega),
      (Nat.log_lt_iff_lt_pow (by norm_num) hn0).1 (by omega)⟩
  · rintro ⟨a, b⟩
    have := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 a
    have := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).2 b
    omega
theorem lo_le_hi (k : ℕ) : lo k ≤ hi k := by
  unfold lo hi
  apply Nat.pow_le_pow_right (by norm_num)
  have : 2 ^ k ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem one_le_lo (k : ℕ) : 1 ≤ lo k := Nat.one_le_two_pow
theorem block_weight {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Ico (lo k) (hi k), (1 / 2 : ℝ) ^ (Lf n + k + 1) = 1 / 2 := by
  have : ∀ n, (1 / 2 : ℝ) ^ (Lf n + k + 1) = (1/2)^(k+1) * (1/2) ^ (Nat.log 2 n) := by
    intro n; unfold Lf; rw [← pow_add]; ring_nf
  simp_rw [this]
  rw [← Finset.mul_sum]
  unfold lo hi
  have h1 := two_le_two_pow hk
  have h2 : 2 ^ k ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [level_sum _ _ (by omega)]
  have : 2 ^ (k + 1) - 2 - (2 ^ k - 2) = 2 ^ k := by rw [pow_succ] at h2 ⊢; omega
  rw [this]; push_cast
  rw [pow_succ, one_div_pow]; field_simp
def hP (i : ℕ+) : ℕ+ := Nat.succPNat (hbf i - 1)
def eP (i : ℕ+) : ℕ := Lf i + hbf i + 1
theorem hP_coe (i : ℕ+) : (hP i : ℕ) = hbf i := by
  unfold hP; rw [Nat.succPNat_coe]; have := one_le_hbf i; omega
theorem primrec_hbfP : Primrec (fun i : ℕ+ => hbf i) := by
  unfold hbf
  exact primrec_log2.comp (Primrec.nat_add.comp (primrec_log2.comp primrec_pval') (Primrec.const 2))
theorem computable_hP : Computable hP :=
  (primrec_succPNat'.comp (Primrec.nat_sub.comp primrec_hbfP (Primrec.const 1))).to_comp
theorem computable_eP : Computable eP := by
  unfold eP Lf
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_log2.comp primrec_pval') primrec_hbfP)
    (Primrec.const 1)).to_comp
def BP (k : ℕ) : Finset ℕ+ := (Finset.Ico (lo k) (hi k)).image Nat.toPNat'
theorem mem_BP {k : ℕ} {i : ℕ+} : i ∈ BP k ↔ lo k ≤ i ∧ (i : ℕ) < hi k := by
  unfold BP; rw [Finset.mem_image]; constructor
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_Ico] at hn
    have : 0 < n := lt_of_lt_of_le (one_le_lo k) hn.1
    rw [Nat.toPNat'_coe, if_pos this]; exact hn
  · rintro h; exact ⟨i, Finset.mem_Ico.2 h, by simp⟩
theorem mem_BP_iff_hP {k : ℕ+} {i : ℕ+} : i ∈ BP k ↔ hP i = k := by
  rw [mem_BP, ← PNat.coe_inj, hP_coe, hbf_eq_iff i.pos k.pos]
theorem sum_BP (k : ℕ) (f : ℕ → ℝ) : ∑ i ∈ BP k, f i = ∑ n ∈ Finset.Ico (lo k) (hi k), f n := by
  unfold BP
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl; intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Nat.toPNat'_coe, if_pos (lt_of_lt_of_le (one_le_lo k) hn.1)]
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
    have h : ((Nat.toPNat' x : ℕ+) : ℕ) = ((Nat.toPNat' y : ℕ+) : ℕ) := by rw [hxy]
    rw [Nat.toPNat'_coe, Nat.toPNat'_coe, if_pos (lt_of_lt_of_le (one_le_lo k) hx.1),
      if_pos (lt_of_lt_of_le (one_le_lo k) hy.1)] at h
    exact h
theorem weight_BP (k : ℕ+) : ∑ i ∈ BP k, (1 / 2 : ℝ) ^ (eP i) = 1 / 2 := by
  rw [Finset.sum_congr rfl (g := fun i : ℕ+ => (1 / 2 : ℝ) ^ (Lf i + k + 1))]
  · rw [sum_BP k (fun n => (1 / 2 : ℝ) ^ (Lf n + k + 1))]; exact block_weight k.pos
  · intro i hi
    have := mem_BP_iff_hP.1 hi
    unfold eP; rw [← hP_coe, this]
theorem fib_hP (k : ℕ+) (s : Finset ℕ+) :
    ∑ i ∈ s.filter (fun i => hP i = k), (1 / 2 : ℝ) ^ (eP i) ≤ 1 := by
  calc _ ≤ ∑ i ∈ BP k, (1 / 2 : ℝ) ^ (eP i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [Finset.mem_filter] at hi; exact mem_BP_iff_hP.2 hi.2
        · intros; positivity
    _ ≤ 1 := by rw [weight_BP]; norm_num
def pvalEmb : ℕ+ ↪ ℕ := ⟨PNat.val, PNat.coe_injective⟩
theorem lemma18_log' (m : UniversalSemimeasure) (U : OptimalPrefixDecoder) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
      c * tail m (t : ℝ) ≤ mass m {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + t : ℕ)) : ℕ∞) < Kobj U ω} := by
  classical
  obtain ⟨a, ha, hdom⟩ := transfer m hP eP computable_hP computable_eP fib_hP
  refine ⟨a / 4, by positivity, fun t => ?_⟩
  set A := {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + t : ℕ)) : ℕ∞) < Kobj U ω} with hA
  have good : ∀ k : ℕ+, t < (k : ℕ) →
      1 / 4 ≤ ∑ i ∈ (BP k).filter (· ∈ A), (1 / 2 : ℝ) ^ (eP i) := by
    intro k hk
    have htot := weight_BP k
    rw [← Finset.sum_filter_add_sum_filter_not (BP k) (· ∈ A)] at htot
    have bad : ∑ i ∈ (BP k).filter (fun i => ¬ i ∈ A), (1 / 2 : ℝ) ^ (eP i) ≤ 1 / 4 := by
      have hK : ∀ i ∈ (BP k).filter (fun i => ¬ i ∈ A), Kobj U i ≠ ⊤ ∧
          (Kobj U i).toNat + 2 ≤ eP i := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have h1 : Kobj U i ≤ ((Nat.log 2 (i : ℕ) + t : ℕ) : ℕ∞) := not_lt.1 hi.2
        have hne : Kobj U i ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
        refine ⟨hne, ?_⟩
        have h2 : (Kobj U i).toNat ≤ Nat.log 2 (i : ℕ) + t := by
          rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact h1
        have h3 := mem_BP_iff_hP.1 hi.1
        unfold eP Lf; rw [← hP_coe, h3]; omega
      calc _ ≤ ∑ i ∈ (BP k).filter (fun i => ¬ i ∈ A),
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((Kobj U i).toNat) := by
            apply Finset.sum_le_sum; intro i hi
            have := (hK i hi).2
            calc (1 / 2 : ℝ) ^ (eP i) ≤ (1 / 2 : ℝ) ^ ((Kobj U i).toNat + 2) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) this
              _ = _ := by rw [pow_add]; ring
        _ = (1 / 4 : ℝ) * ∑ x ∈ ((BP k).filter (fun i => ¬ i ∈ A)).map pvalEmb,
              (1 / 2 : ℝ) ^ ((U.K x noCond).toNat) := by
            rw [Finset.mul_sum, Finset.sum_map]; rfl
        _ ≤ (1 / 4 : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply kraft_K
            intro x hx
            rw [Finset.mem_map] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            exact (hK i hi).1
        _ = 1 / 4 := by ring
    linarith
  have key : tail m (t : ℝ) ≤ (4 / a) * mass m A := by
    rw [tail_eq_mass]
    apply mass_le_of_sum_le
    intro s hs
    have hdisj : (s : Set ℕ+).PairwiseDisjoint (fun k => (BP k).filter (· ∈ A)) := by
      intro k _ k' _ hkk'
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_filter] at hi hi'
      exact hkk' ((mem_BP_iff_hP.1 hi.1).symm.trans (mem_BP_iff_hP.1 hi'.1))
    calc ∑ k ∈ s, m.w k
        ≤ ∑ k ∈ s, 4 * (m.w k * ∑ i ∈ (BP k).filter (· ∈ A), (1 / 2 : ℝ) ^ (eP i)) := by
          apply Finset.sum_le_sum; intro k hk
          have := good k (hs k hk); have := w_nonneg m k; nlinarith
      _ = 4 * ∑ k ∈ s, ∑ i ∈ (BP k).filter (· ∈ A), m.w (hP i) * (1 / 2 : ℝ) ^ (eP i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mem_filter] at hi; rw [mem_BP_iff_hP.1 hi.1]
      _ ≤ 4 * ∑ k ∈ s, ∑ i ∈ (BP k).filter (· ∈ A), m.w i / a := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro i _
          rw [le_div_iff₀ ha, mul_comm]; exact hdom i
      _ = (4 / a) * ∑ i ∈ s.biUnion (fun k => (BP k).filter (· ∈ A)), m.w i := by
          rw [Finset.sum_biUnion hdisj]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ (4 / a) * mass m A := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_mass
          intro i hi
          rw [Finset.mem_biUnion] at hi
          obtain ⟨k, _, hk⟩ := hi
          exact (Finset.mem_filter.1 hk).2
  calc a / 4 * tail m (t : ℝ) ≤ a / 4 * ((4 / a) * mass m A) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = mass m A := by field_simp
def g3 (C α : ℕ) : ℕ := α + 2 ^ (2 ^ α + 1) + C
def H3 (C j : ℕ) : ℕ := g3 C j + j + 1
theorem g3_mono (C : ℕ) : Monotone (g3 C) := by
  intro a b hab
  unfold g3
  have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have : 2 ^ (2 ^ a + 1) ≤ 2 ^ (2 ^ b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem H3_strictMono (C : ℕ) : StrictMono (H3 C) := by
  intro a b hab; unfold H3; have := g3_mono C hab.le; omega
def F3 (C i : ℕ) : ℕ := Nat.findGreatest (fun j => H3 C j ≤ i) i
def h3 (C : ℕ) (i : ℕ+) : ℕ+ := Nat.succPNat (F3 C i)
def e3 (C : ℕ) (i : ℕ+) : ℕ := if (i : ℕ) = H3 C (F3 C i) then 2 else (i : ℕ) + 2
theorem primrec_H3 (C : ℕ) : Primrec (H3 C) := by
  unfold H3 g3
  have hp := primrec_pow'
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    Primrec.id (hp.comp (Primrec.const 2) (Primrec.nat_add.comp (hp.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)))) (Primrec.const C)) Primrec.id) (Primrec.const 1)
theorem primrec_F3 (C : ℕ) : Primrec (fun i : ℕ+ => F3 C i) := by
  unfold F3
  exact Primrec.nat_findGreatest primrec_pval'
    (Primrec.nat_le.comp ((primrec_H3 C).comp Primrec.snd) (primrec_pval'.comp Primrec.fst))
theorem computable_h3 (C : ℕ) : Computable (h3 C) :=
  (primrec_succPNat'.comp (primrec_F3 C)).to_comp
theorem computable_e3 (C : ℕ) : Computable (e3 C) := by
  unfold e3
  exact (Primrec.ite (Primrec.eq.comp primrec_pval' ((primrec_H3 C).comp (primrec_F3 C)))
    (Primrec.const 2) (Primrec.nat_add.comp primrec_pval' (Primrec.const 2))).to_comp
theorem F3_H3 (C j : ℕ) : F3 C (H3 C j) = j := by
  unfold F3
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by unfold H3; omega, fun _ => le_rfl, fun n hn _ hle => ?_⟩
  exact absurd hle (not_le.2 (H3_strictMono C hn))
theorem fib_h3 (C : ℕ) (k : ℕ+) (s : Finset ℕ+) :
    ∑ i ∈ s.filter (fun i => h3 C i = k), (1 / 2 : ℝ) ^ (e3 C i) ≤ 1 := by
  classical
  set s' := s.filter (fun i => h3 C i = k)
  have hle : ∀ i ∈ s', (1 / 2 : ℝ) ^ (e3 C i) ≤
      (if (i : ℕ) = H3 C ((k : ℕ) - 1) then 1 / 4 else 0) + (1 / 2 : ℝ) ^ ((i : ℕ) + 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hk : (k : ℕ) - 1 = F3 C i := by
      rw [← hi.2]; unfold h3; rw [Nat.succPNat_coe]; omega
    rw [hk]; unfold e3
    split_ifs <;> norm_num
  calc _ ≤ ∑ i ∈ s', ((if (i : ℕ) = H3 C ((k : ℕ) - 1) then 1 / 4 else 0) +
        (1 / 2 : ℝ) ^ ((i : ℕ) + 2)) := Finset.sum_le_sum hle
    _ = ∑ i ∈ s', (if (i : ℕ) = H3 C ((k : ℕ) - 1) then (1 / 4 : ℝ) else 0) +
        ∑ x ∈ s'.map pvalEmb, (1 / 2 : ℝ) ^ (x + 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_map]; rfl
    _ ≤ 1 / 4 + 1 / 2 := by
        apply add_le_add
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have : (s'.filter (fun i : ℕ+ => (i : ℕ) = H3 C ((k : ℕ) - 1))).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro a ha b hb
            rw [Finset.mem_filter] at ha hb
            exact PNat.coe_injective (ha.2.trans hb.2.symm)
          have : ((s'.filter (fun i : ℕ+ => (i : ℕ) = H3 C ((k : ℕ) - 1))).card : ℝ) ≤ 1 := by
            exact_mod_cast this
          nlinarith
        · have hsum : Summable (fun x : ℕ => (1 / 2 : ℝ) ^ (x + 2)) := by
            simp_rw [pow_add]; exact summable_geometric_two.mul_right _
          calc _ ≤ ∑' x : ℕ, (1 / 2 : ℝ) ^ (x + 2) :=
                Summable.sum_le_tsum _ (fun _ _ => by positivity) hsum
            _ = 1 / 2 := by
                simp_rw [pow_add]; rw [tsum_mul_right, tsum_geometric_two]; norm_num
    _ ≤ 1 := by norm_num
theorem lemma3_dexp' (m : UniversalSemimeasure) (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℕ,
      c * tail m (α : ℝ) ≤ tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) := by
  classical
  obtain ⟨a, ha, hdom⟩ := transfer m (h3 C) (e3 C) (computable_h3 C) (computable_e3 C) (fib_h3 C)
  refine ⟨a / 4, by positivity, fun α => ?_⟩
  let ip : ℕ+ → ℕ+ := fun k => ⟨H3 C ((k : ℕ) - 1), by unfold H3; omega⟩
  have hip : ∀ k : ℕ+, m.w k ≤ (4 / a) * m.w (ip k) := by
    intro k
    have hh : h3 C (ip k) = k := by
      apply PNat.eq; unfold h3; rw [Nat.succPNat_coe]
      show F3 C (H3 C ((k : ℕ) - 1)) + 1 = k
      rw [F3_H3]; have := k.pos; omega
    have he : e3 C (ip k) = 2 := by
      unfold e3; rw [if_pos]; show H3 C ((k : ℕ) - 1) = H3 C (F3 C (H3 C ((k : ℕ) - 1)))
      rw [F3_H3]
    have := hdom (ip k)
    rw [hh, he] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  have key : tail m (α : ℝ) ≤ (4 / a) * tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) := by
    rw [tail_eq_mass, tail_eq_mass]
    apply mass_le_of_sum_le
    intro s hs
    calc ∑ k ∈ s, m.w k ≤ ∑ k ∈ s, (4 / a) * m.w (ip k) := Finset.sum_le_sum fun k _ => hip k
      _ = (4 / a) * ∑ i ∈ s.image ip, m.w i := by
          rw [Finset.mul_sum, Finset.sum_image]
          intro x _ y _ hxy
          have h1 : H3 C ((x : ℕ) - 1) = H3 C ((y : ℕ) - 1) := congrArg PNat.val hxy
          have h2 := (H3_strictMono C).injective h1
          have := x.pos; have := y.pos
          exact PNat.eq (by omega)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_mass
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          have hk' : α < (k : ℕ) := hs k hk
          show α + 2 ^ (2 ^ α + 1) + C < H3 C ((k : ℕ) - 1)
          have := g3_mono C (show α ≤ (k : ℕ) - 1 by omega)
          unfold H3; unfold g3 at this ⊢; omega
  calc a / 4 * tail m (α : ℝ) ≤ a / 4 * ((4 / a) * tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp
end Kern
theorem lemma18_log (m : UniversalSemimeasure) (U : OptimalPrefixDecoder) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
      c * tail m (t : ℝ) ≤ mass m {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + t : ℕ)) : ℕ∞) < Kobj U ω} :=
  Kern.lemma18_log' m U
theorem lemma3_dexp (m : UniversalSemimeasure) (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℕ,
      c * tail m (α : ℝ) ≤ tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) :=
  Kern.lemma3_dexp' m C
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
namespace L3G
open Kern
variable (g : ℕ → ℕ)
def H3 (j : ℕ) : ℕ := g j + j + 1
theorem H3_strictMono (hg : Monotone g) : StrictMono (H3 g) := by
  intro a b hab; unfold H3; have := hg hab.le; omega
def F3 (i : ℕ) : ℕ := Nat.findGreatest (fun j => H3 g j ≤ i) i
def h3 (i : ℕ+) : ℕ+ := Nat.succPNat (F3 g i)
def e3 (i : ℕ+) : ℕ := if (i : ℕ) = H3 g (F3 g i) then 2 else (i : ℕ) + 2
theorem computable_H3 (hg : Computable g) : Computable (H3 g) := by
  unfold H3
  exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hg Computable.id)
    (Computable.const 1))
def fgRec (i : ℕ) : ℕ :=
  Nat.rec 0 (fun y IH => bif decide (H3 g (y + 1) ≤ i) then y + 1 else IH) i
theorem fgRec_eq_aux (i n : ℕ) :
    (Nat.rec 0 (fun y IH => bif decide (H3 g (y + 1) ≤ i) then y + 1 else IH) n : ℕ) =
      Nat.findGreatest (fun j => H3 g j ≤ i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.findGreatest_succ]
    simp only at ih ⊢
    rw [ih]
    by_cases h : H3 g (n + 1) ≤ i <;> simp [h]
theorem fgRec_eq (i : ℕ) : fgRec g i = F3 g i := fgRec_eq_aux g i i
theorem computable_F3 (hg : Computable g) : Computable (F3 g) := by
  have hH := computable_H3 g hg
  have hle : Computable₂ (fun a b : ℕ => decide (a ≤ b)) :=
    (primrecRel_iff_primrec_decide.1 Primrec.nat_le).to_comp
  have : Computable (fgRec g) := by
    refine (Computable.nat_rec (f := fun i => i) (g := fun _ => 0)
      (h := fun i p => bif decide (H3 g (p.1 + 1) ≤ i) then p.1 + 1 else p.2)
      Computable.id (Computable.const 0) ?_).of_eq fun i => rfl
    refine Computable.cond ?_ (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
    exact hle.comp (hH.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
      Computable.fst
  exact this.of_eq (fgRec_eq g)
theorem computable_h3 (hg : Computable g) : Computable (h3 g) :=
  primrec_succPNat'.to_comp.comp ((computable_F3 g hg).comp primrec_pval'.to_comp)
theorem computable_e3 (hg : Computable g) : Computable (e3 g) := by
  have hF := (computable_F3 g hg).comp primrec_pval'.to_comp
  have heq : Computable₂ (fun a b : ℕ => decide (a = b)) :=
    (primrecRel_iff_primrec_decide.1 Primrec.eq).to_comp
  have : Computable (fun i : ℕ+ => bif decide ((i : ℕ) = H3 g (F3 g i)) then 2 else (i : ℕ) + 2) :=
    Computable.cond (heq.comp primrec_pval'.to_comp ((computable_H3 g hg).comp hF))
      (Computable.const 2) (Primrec.nat_add.to_comp.comp primrec_pval'.to_comp (Computable.const 2))
  refine this.of_eq fun i => ?_
  unfold e3
  by_cases h : (i : ℕ) = H3 g (F3 g i)
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl
theorem F3_H3 (hg : Monotone g) (j : ℕ) : F3 g (H3 g j) = j := by
  unfold F3
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by unfold H3; omega, fun _ => le_rfl, fun n hn _ hle => ?_⟩
  exact absurd hle (not_le.2 (H3_strictMono g hg hn))
theorem fib_h3 (k : ℕ+) (s : Finset ℕ+) :
    ∑ i ∈ s.filter (fun i => h3 g i = k), (1 / 2 : ℝ) ^ (e3 g i) ≤ 1 := by
  classical
  set s' := s.filter (fun i => h3 g i = k)
  have hle : ∀ i ∈ s', (1 / 2 : ℝ) ^ (e3 g i) ≤
      (if (i : ℕ) = H3 g ((k : ℕ) - 1) then 1 / 4 else 0) + (1 / 2 : ℝ) ^ ((i : ℕ) + 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hk : (k : ℕ) - 1 = F3 g i := by
      rw [← hi.2]; unfold h3; rw [Nat.succPNat_coe]; omega
    rw [hk]; unfold e3
    split_ifs <;> norm_num
  calc _ ≤ ∑ i ∈ s', ((if (i : ℕ) = H3 g ((k : ℕ) - 1) then 1 / 4 else 0) +
        (1 / 2 : ℝ) ^ ((i : ℕ) + 2)) := Finset.sum_le_sum hle
    _ = ∑ i ∈ s', (if (i : ℕ) = H3 g ((k : ℕ) - 1) then (1 / 4 : ℝ) else 0) +
        ∑ x ∈ s'.map pvalEmb, (1 / 2 : ℝ) ^ (x + 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_map]; rfl
    _ ≤ 1 / 4 + 1 / 2 := by
        apply add_le_add
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have : (s'.filter (fun i : ℕ+ => (i : ℕ) = H3 g ((k : ℕ) - 1))).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro a ha b hb
            rw [Finset.mem_filter] at ha hb
            exact PNat.coe_injective (ha.2.trans hb.2.symm)
          have : ((s'.filter (fun i : ℕ+ => (i : ℕ) = H3 g ((k : ℕ) - 1))).card : ℝ) ≤ 1 := by
            exact_mod_cast this
          nlinarith
        · have hsum : Summable (fun x : ℕ => (1 / 2 : ℝ) ^ (x + 2)) := by
            simp_rw [pow_add]; exact summable_geometric_two.mul_right _
          calc _ ≤ ∑' x : ℕ, (1 / 2 : ℝ) ^ (x + 2) :=
                Summable.sum_le_tsum _ (fun _ _ => by positivity) hsum
            _ = 1 / 2 := by
                simp_rw [pow_add]; rw [tsum_mul_right, tsum_geometric_two]; norm_num
    _ ≤ 1 := by norm_num
theorem lemma3_gen (m : UniversalSemimeasure) (hgc : Computable g) (hg : Monotone g) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℕ, c * tail m (α : ℝ) ≤ tail m (g α : ℝ) := by
  classical
  obtain ⟨a, ha, hdom⟩ := transfer m (h3 g) (e3 g) (computable_h3 g hgc) (computable_e3 g hgc) (fib_h3 g)
  refine ⟨a / 4, by positivity, fun α => ?_⟩
  let ip : ℕ+ → ℕ+ := fun k => ⟨H3 g ((k : ℕ) - 1), by unfold H3; omega⟩
  have hip : ∀ k : ℕ+, m.w k ≤ (4 / a) * m.w (ip k) := by
    intro k
    have hh : h3 g (ip k) = k := by
      apply PNat.eq; unfold h3; rw [Nat.succPNat_coe]
      show F3 g (H3 g ((k : ℕ) - 1)) + 1 = k
      rw [F3_H3 g hg]; have := k.pos; omega
    have he : e3 g (ip k) = 2 := by
      unfold e3; rw [if_pos]; show H3 g ((k : ℕ) - 1) = H3 g (F3 g (H3 g ((k : ℕ) - 1)))
      rw [F3_H3 g hg]
    have := hdom (ip k)
    rw [hh, he] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  have key : tail m (α : ℝ) ≤ (4 / a) * tail m (g α : ℝ) := by
    rw [tail_eq_mass, tail_eq_mass]
    apply mass_le_of_sum_le
    intro s hs
    calc ∑ k ∈ s, m.w k ≤ ∑ k ∈ s, (4 / a) * m.w (ip k) := Finset.sum_le_sum fun k _ => hip k
      _ = (4 / a) * ∑ i ∈ s.image ip, m.w i := by
          rw [Finset.mul_sum, Finset.sum_image]
          intro x _ y _ hxy
          have h1 : H3 g ((x : ℕ) - 1) = H3 g ((y : ℕ) - 1) := congrArg PNat.val hxy
          have h2 := (H3_strictMono g hg).injective h1
          have := x.pos; have := y.pos
          exact PNat.eq (by omega)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_mass
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          have hk' : α < (k : ℕ) := hs k hk
          show g α < H3 g ((k : ℕ) - 1)
          have := hg (show α ≤ (k : ℕ) - 1 by omega)
          unfold H3; omega
  calc a / 4 * tail m (α : ℝ) ≤ a / 4 * ((4 / a) * tail m (g α : ℝ)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp
end L3G
end UNAux
end UniversalNonstochastic.Main
open UniversalNonstochastic.Main in
theorem solution (m : UniversalSemimeasure) (g : ℕ → ℕ) (hg_comp : Computable g)
    (hg_mono : Monotone g) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ t : ℕ, cg * tail m (t : ℝ) ≤ tail m (g t : ℝ) :=
  UniversalNonstochastic.Main.UNAux.L3G.lemma3_gen g m hg_comp hg_mono
