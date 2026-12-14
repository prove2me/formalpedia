-- Prove2me | solution 1 for SunGroupIso.Class2.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:03:47.083343+00:00
-- url     : https://prove2.me/submissions/76d9cef5-7f4c-49f3-9f3f-a1725014009a

import Mathlib
import Definitions.hex_56.hex_a3.Def_SunGroupIso_Class2_Basic

set_option autoImplicit false

open scoped Classical commutatorElement

open SunGroupIso.Class2
open ExponomialAssortment.FPTAS (encodeNat)
open GroupIsoPoly (encPair cayley)

namespace P2M_6160be91

/-! ### Ordered products in a monoid -/

section MonoidLemmas
variable {M : Type*} [Monoid M]

lemma prodPow_zero' {n : ℕ} (x : Fin n → M) : prodPow x (fun _ => 0) = 1 := by
  unfold prodPow; simp

lemma prodPow_zero_len (x : Fin 0 → M) (m : Fin 0 → ℕ) : prodPow x m = 1 := by
  unfold prodPow; simp

lemma prodPow_succ {n : ℕ} (x : Fin (n + 1) → M) (m : Fin (n + 1) → ℕ) :
    prodPow x m = x 0 ^ m 0 * prodPow (fun i => x i.succ) (fun i => m i.succ) := by
  unfold prodPow; rw [List.ofFn_succ, List.prod_cons]

lemma prodPow_add_split {k k' : ℕ} (x : Fin (k + k') → M) (m : Fin (k + k') → ℕ) :
    prodPow x m = prodPow (fun i => x (Fin.castAdd k' i)) (fun i => m (Fin.castAdd k' i)) *
      prodPow (fun j => x (Fin.natAdd k j)) (fun j => m (Fin.natAdd k j)) := by
  unfold prodPow
  rw [List.ofFn_add, List.prod_append]
  rfl

lemma prodPow_mod {n : ℕ} (x : Fin n → M) (m : Fin n → ℕ) :
    prodPow x (fun i => m i % orderOf (x i)) = prodPow x m := by
  unfold prodPow; simp only [pow_mod_orderOf]

lemma map_prodPow {N : Type*} [Monoid N] (φ : M →* N) {n : ℕ} (x : Fin n → M)
    (m : Fin n → ℕ) : φ (prodPow x m) = prodPow (fun i => φ (x i)) m := by
  unfold prodPow
  rw [map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_pow]

lemma prodPow_split {n : ℕ} (b : Fin n → M) (β : Fin n → ℕ) (j : Fin n) :
    prodPow b β = prodPow b (fun l => if l < j then β l else 0) * b j ^ β j *
      prodPow b (fun l => if j < l then β l else 0) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [prodPow_succ b β, prodPow_succ b (fun l => if l < j then β l else 0),
      prodPow_succ b (fun l => if j < l then β l else 0)]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [lt_self_iff_false, if_false, pow_zero, one_mul, Fin.not_lt_zero,
        Fin.succ_pos, if_true, prodPow_zero']
    · have := ih (fun l => b l.succ) (fun l => β l.succ) j'
      simp only [Fin.succ_pos, if_true, Fin.not_lt_zero, if_false, pow_zero, one_mul,
        Fin.succ_lt_succ_iff]
      rw [this]
      simp only [mul_assoc]

lemma prodPow_single {n : ℕ} (x : Fin n → M) (i : Fin n) :
    prodPow x (Pi.single i 1) = x i := by
  rw [prodPow_split x _ i]
  have h1 : (fun l => if l < i then (Pi.single i 1 : Fin n → ℕ) l else 0) = fun _ => 0 := by
    funext l; split_ifs with h
    · exact Pi.single_eq_of_ne (ne_of_lt h) _
    · rfl
  have h2 : (fun l => if i < l then (Pi.single i 1 : Fin n → ℕ) l else 0) = fun _ => 0 := by
    funext l; split_ifs with h
    · exact Pi.single_eq_of_ne (ne_of_gt h) _
    · rfl
  rw [h1, h2, prodPow_zero', Pi.single_eq_same]
  simp

lemma prodPow_mem {Q : Type*} [Group Q] {n : ℕ} (A : Subgroup Q) (x : Fin n → Q)
    (hx : ∀ i, x i ∈ A) (m : Fin n → ℕ) : prodPow x m ∈ A := by
  induction n with
  | zero => rw [prodPow_zero_len]; exact A.one_mem
  | succ n ih =>
    rw [prodPow_succ]
    exact A.mul_mem (A.pow_mem (hx 0) _) (ih _ (fun i => hx _) _)

end MonoidLemmas

/-! ### Class-two identities -/

section Class2
variable {Q : Type*} [Group Q]

lemma central_comm {c : Q} (hc : c ∈ Subgroup.center Q) (y : Q) : c * y = y * c :=
  (Subgroup.mem_center_iff.mp hc y).symm

lemma mul_eq_comm_mul (u v : Q) : u * v = ⁅u, v⁆ * v * u := by
  rw [commutatorElement_def]; group

lemma comm_mul_left (hc : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q) (u v w : Q) :
    ⁅u * v, w⁆ = ⁅u, w⁆ * ⁅v, w⁆ := by
  have h1 : ⁅u * v, w⁆ = u * ⁅v, w⁆ * u⁻¹ * ⁅u, w⁆ := by
    simp only [commutatorElement_def]; group
  rw [h1, ← central_comm (hc v w) u, mul_inv_cancel_right]
  exact central_comm (hc v w) _

lemma comm_pow_left (hc : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q) (u w : Q) (n : ℕ) :
    ⁅u ^ n, w⁆ = ⁅u, w⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, comm_mul_left hc, ih, pow_succ]

lemma comm_prodPow (hc : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q) {n : ℕ} (b : Fin n → Q)
    (β : Fin n → ℕ) (w : Q) : ⁅prodPow b β, w⁆ = prodPow (fun l => ⁅b l, w⁆) β := by
  induction n with
  | zero => simp [prodPow_zero_len]
  | succ n ih =>
    rw [prodPow_succ, prodPow_succ (fun l => ⁅b l, w⁆), comm_mul_left hc, comm_pow_left hc, ih]

lemma push (hc : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q) {n : ℕ} (b : Fin n → Q)
    (β : Fin n → ℕ) (j : Fin n) :
    prodPow b β * b j = ⁅prodPow b (fun l => if j < l then β l else 0), b j⁆ *
      prodPow b (Function.update β j (β j + 1)) := by
  rw [prodPow_split b β j, prodPow_split b (Function.update β j (β j + 1)) j]
  have hL : (fun l => if l < j then Function.update β j (β j + 1) l else 0) =
      (fun l => if l < j then β l else 0) := by
    funext l; split_ifs with h
    · rw [Function.update_of_ne (ne_of_lt h)]
    · rfl
  have hR : (fun l => if j < l then Function.update β j (β j + 1) l else 0) =
      (fun l => if j < l then β l else 0) := by
    funext l; split_ifs with h
    · rw [Function.update_of_ne (ne_of_gt h)]
    · rfl
  rw [hL, hR, Function.update_self]
  set L := prodPow b (fun l => if l < j then β l else 0)
  set R := prodPow b (fun l => if j < l then β l else 0)
  have hRb : R * b j = ⁅R, b j⁆ * b j * R := mul_eq_comm_mul R (b j)
  have hcen : ⁅R, b j⁆ ∈ Subgroup.center Q := hc _ _
  calc L * b j ^ β j * R * b j = L * b j ^ β j * (R * b j) := by rw [mul_assoc]
    _ = L * b j ^ β j * (⁅R, b j⁆ * b j * R) := by rw [hRb]
    _ = ⁅R, b j⁆ * (L * b j ^ β j * (b j * R)) := by
        rw [mul_assoc ⁅R, b j⁆ (b j) R, ← mul_assoc (L * b j ^ β j) ⁅R, b j⁆,
          ← central_comm hcen (L * b j ^ β j), mul_assoc]
    _ = ⁅R, b j⁆ * (L * b j ^ (β j + 1) * R) := by
        rw [pow_succ]; simp only [mul_assoc]

lemma wrap {n : ℕ} (b : Fin n → Q) (β : Fin n → ℕ) (j : Fin n) (e : ℕ)
    (he : b j ^ e ∈ Subgroup.center Q) :
    prodPow b (Function.update β j e) = b j ^ e * prodPow b (Function.update β j 0) := by
  rw [prodPow_split b (Function.update β j e) j, prodPow_split b (Function.update β j 0) j]
  have hL : ∀ v : ℕ, (fun l => if l < j then Function.update β j v l else 0) =
      (fun l => if l < j then β l else 0) := by
    intro v; funext l; split_ifs with h
    · rw [Function.update_of_ne (ne_of_lt h)]
    · rfl
  have hR : ∀ v : ℕ, (fun l => if j < l then Function.update β j v l else 0) =
      (fun l => if j < l then β l else 0) := by
    intro v; funext l; split_ifs with h
    · rw [Function.update_of_ne (ne_of_gt h)]
    · rfl
  rw [hL e, hR e, hL 0, hR 0, Function.update_self, Function.update_self, pow_zero, mul_one,
    ← central_comm he, mul_assoc]

lemma prodPow_add_central {n : ℕ} (x : Fin n → Q) (hx : ∀ i, x i ∈ Subgroup.center Q)
    (m m' : Fin n → ℕ) : prodPow x (m + m') = prodPow x m * prodPow x m' := by
  induction n with
  | zero => simp [prodPow_zero_len]
  | succ n ih =>
    rw [prodPow_succ, prodPow_succ x m, prodPow_succ x m', Pi.add_apply, pow_add]
    have : prodPow (fun i => x i.succ) (fun i => (m + m') i.succ) =
        prodPow (fun i => x i.succ) (fun i => m i.succ) *
          prodPow (fun i => x i.succ) (fun i => m' i.succ) :=
      ih (fun i => x i.succ) (fun i => hx _) (fun i => m i.succ) (fun i => m' i.succ)
    rw [this]
    have hc : x 0 ^ m' 0 ∈ Subgroup.center Q := Subgroup.pow_mem _ (hx 0) _
    rw [mul_assoc (x 0 ^ m 0) (prodPow (fun i => x i.succ) fun i => m i.succ),
      ← mul_assoc (prodPow (fun i => x i.succ) fun i => m i.succ),
      ← central_comm hc (prodPow (fun i => x i.succ) fun i => m i.succ)]
    simp only [mul_assoc]

end Class2

/-! ### Normal forms -/

/-- The vector of the orders `t_i` of Lemma 3.1. -/
noncomputable def tvec {Q : Type*} [Group Q] (k k' : ℕ) (g : Fin (k + k') → Q) : Fin (k + k') → ℕ :=
  fun i => if i.val < k then orderOf (g i) else orderOf (tl (g i))

lemma tvec_castAdd {Q : Type*} [Group Q] {k k' : ℕ} (g : Fin (k + k') → Q) (i : Fin k) :
    tvec k k' g (Fin.castAdd k' i) = orderOf (g (Fin.castAdd k' i)) := by
  simp [tvec, i.2]

lemma tvec_natAdd {Q : Type*} [Group Q] {k k' : ℕ} (g : Fin (k + k') → Q) (j : Fin k') :
    tvec k k' g (Fin.natAdd k j) = orderOf (tl (g (Fin.natAdd k j))) := by
  simp [tvec]

lemma tl_prodPow {Q : Type*} [Group Q] {n : ℕ} (x : Fin n → Q) (m : Fin n → ℕ) :
    tl (prodPow x m) = prodPow (fun i => tl (x i)) m :=
  map_prodPow (qmap Q) x m

lemma tl_eq_one_iff {Q : Type*} [Group Q] (x : Q) : tl x = 1 ↔ x ∈ Subgroup.center Q :=
  QuotientGroup.eq_one_iff x

lemma nf_unique {Q : Type*} [Group Q] {k k' : ℕ} (g : Fin (k + k') → Q) (t : Fin (k + k') → ℕ)
    (hZ : DecompWith (Subgroup.center Q) (fun i => g (Fin.castAdd k' i)) ⊥)
    (hQ : DecompWith ⊤ (fun j => tl (g (Fin.natAdd k j))) ⊥)
    (ht1 : ∀ i, t (Fin.castAdd k' i) = orderOf (g (Fin.castAdd k' i)))
    (ht2 : ∀ j, t (Fin.natAdd k j) = orderOf (tl (g (Fin.natAdd k j)))) (x : Q) :
    ∃! m : Fin (k + k') → ℕ, (∀ i, m i < t i) ∧ x = prodPow g m := by
  set a : Fin k → Q := fun i => g (Fin.castAdd k' i) with ha
  set b : Fin k' → Q := fun j => g (Fin.natAdd k j) with hb
  have haZ : ∀ i, a i ∈ Subgroup.center Q := hZ.1
  obtain ⟨⟨β, c⟩, ⟨hβ, hc, hxβ⟩, huQ⟩ := hQ.2.2 (tl x) (Subgroup.mem_top _)
  simp only at hβ hc hxβ
  rw [Subgroup.mem_bot.mp hc, mul_one] at hxβ
  have hz : x * (prodPow b β)⁻¹ ∈ Subgroup.center Q := by
    rw [← tl_eq_one_iff]
    have : tl (x * (prodPow b β)⁻¹) = tl x * (tl (prodPow b β))⁻¹ := rfl
    rw [this, tl_prodPow, ← hxβ, mul_inv_cancel]
  obtain ⟨⟨α, d⟩, ⟨hα, hd, hzα⟩, huZ⟩ := hZ.2.2 _ hz
  simp only at hα hd hzα
  rw [Subgroup.mem_bot.mp hd, mul_one] at hzα
  refine ⟨Fin.append α β, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, ht1]; exact hα i
    · rw [Fin.append_right, ht2]; exact hβ j
  · rw [prodPow_add_split]
    simp only [Fin.append_left, Fin.append_right]
    rw [← ha, ← hb, ← hzα, inv_mul_cancel_right]
  · rintro m ⟨hm, hxm⟩
    rw [prodPow_add_split] at hxm
    set α' : Fin k → ℕ := fun i => m (Fin.castAdd k' i)
    set β' : Fin k' → ℕ := fun j => m (Fin.natAdd k j)
    have hA' : prodPow a α' ∈ Subgroup.center Q := prodPow_mem _ a haZ α'
    -- the quotient coordinates
    have hβ' : β' = β := by
      have h1 := huQ (β', 1) ⟨fun j => by rw [← ht2]; exact hm _, Subgroup.one_mem _, ?_⟩
      · exact congrArg Prod.fst h1
      · simp only
        rw [mul_one, ← tl_prodPow]
        have : tl x = tl (prodPow a α') * tl (prodPow b β') := by
          rw [hxm]; rfl
        rw [this, (tl_eq_one_iff _).mpr hA', one_mul]
    have hα' : α' = α := by
      have h1 := huZ (α', 1) ⟨fun i => by rw [← ht1]; exact hm _, Subgroup.one_mem _, ?_⟩
      · exact congrArg Prod.fst h1
      · simp only
        rw [mul_one, ← hβ', hxm, mul_inv_cancel_right]
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact congrFun hα' i
    · rw [Fin.append_right]; exact congrFun hβ' j


/-! ### Generic helpers -/

lemma prodPow_mem_submonoid {M : Type*} [Monoid M] {n : ℕ} (S : Submonoid M) (x : Fin n → M)
    (hx : ∀ i, x i ∈ S) (m : Fin n → ℕ) : prodPow x m ∈ S := by
  induction n with
  | zero => rw [prodPow_zero_len]; exact S.one_mem
  | succ n ih =>
    rw [prodPow_succ]
    exact S.mul_mem (S.pow_mem (hx 0) _) (ih _ (fun i => hx _) _)

lemma prodPow_congr {M : Type*} [Monoid M] {n : ℕ} (x y : Fin n → M) (m : Fin n → ℕ)
    (hxy : ∀ l, m l ≠ 0 → x l = y l) : prodPow x m = prodPow y m := by
  unfold prodPow
  have : (fun l => x l ^ m l) = (fun l => y l ^ m l) := funext fun l => by
    by_cases hl : m l = 0
    · simp [hl]
    · rw [hxy l hl]
  rw [this]

lemma tl_pow {Q : Type*} [Group Q] (x : Q) (n : ℕ) : tl (x ^ n) = tl x ^ n :=
  map_pow (qmap Q) x n

/-- Transfer of a direct-sum decomposition along an injective homomorphism. -/
lemma decomp_map {Q Q' : Type*} [Group Q] [Group Q'] (ψ : Q →* Q') (hψ : Function.Injective ψ)
    {A B : Subgroup Q} {n : ℕ} {x : Fin n → Q} (hd : DecompWith A x B) :
    DecompWith (A.map ψ) (fun i => ψ (x i)) (B.map ψ) := by
  obtain ⟨hxA, hBA, hu⟩ := hd
  refine ⟨fun i => Subgroup.mem_map_of_mem ψ (hxA i), Subgroup.map_mono hBA, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨⟨m, c⟩, ⟨hm, hc, hmc⟩, huniq⟩ := hu a ha
  simp only at hm hc hmc
  refine ⟨(m, ψ c), ⟨fun i => ?_, Subgroup.mem_map_of_mem ψ hc, ?_⟩, ?_⟩
  · simp only
    rw [orderOf_injective ψ hψ]; exact hm i
  · simp only
    rw [hmc, map_mul, map_prodPow]
  · rintro ⟨m', c'⟩ ⟨hm', hc', hmc'⟩
    simp only at hm' hc' hmc'
    obtain ⟨d, hd, rfl⟩ := hc'
    have e : a = prodPow x m' * d := by
      apply hψ
      rw [hmc', map_mul, map_prodPow]
    have := huniq (m', d) ⟨fun i => by rw [← orderOf_injective ψ hψ]; exact hm' i, hd, e⟩
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩

lemma map_center_equiv {G H : Type*} [Group G] [Group H] (φ : G ≃* H) :
    (Subgroup.center G).map (φ : G →* H) = Subgroup.center H := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ∀ g, g * x = x * g := Subgroup.mem_center_iff.mp hx
    show φ x ∈ Subgroup.center H
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨w, rfl⟩ := φ.surjective z
    rw [← map_mul, ← map_mul, hx' w]
  · intro hy
    refine ⟨φ.symm y, ?_, by simp⟩
    have hy' : ∀ g, g * y = y * g := Subgroup.mem_center_iff.mp hy
    show φ.symm y ∈ Subgroup.center G
    rw [Subgroup.mem_center_iff]
    intro z
    apply φ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, hy' (φ z)]

lemma comm_central_of_class2 {p : ℕ} {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroupClass2 p Q)
    (u v : Q) : ⁅u, v⁆ ∈ Subgroup.center Q :=
  hQ.2.1 (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))

lemma qt_comm {Q : Type*} [Group Q] (hc : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q) (x y : Qt Q) :
    x * y = y * x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [this]; exact hc _ _

/-! ### Existence of decompositions (structure theorem) -/

section Comm
variable {G : Type*} [CommGroup G]

lemma prodPow_eq_prod {k : ℕ} (x : Fin k → G) (m : Fin k → ℕ) :
    prodPow x m = ∏ i, x i ^ m i := by
  unfold prodPow
  rw [List.prod_ofFn]

/-- The normal-form map `(m, c) ↦ x^m c`, on reduced exponents. -/
noncomputable def nfm {k : ℕ} (x : Fin k → G) (K : Subgroup G) :
    ((i : Fin k) → Fin (orderOf (x i))) × K → G :=
  fun q => prodPow x (fun i => (q.1 i : ℕ)) * q.2

lemma decomp_of_card [Finite G] {A K : Subgroup G} {k : ℕ} (x : Fin k → G)
    (hxA : ∀ i, x i ∈ A) (hKA : K ≤ A)
    (hgen : ∀ a ∈ A, ∃ m : Fin k → ℕ, ∃ c ∈ K, a = prodPow x m * c)
    (hcard : (∏ i, orderOf (x i)) * Nat.card K ≤ Nat.card A) : DecompWith A x K := by
  let Φ : ((i : Fin k) → Fin (orderOf (x i))) × K → A := fun q =>
    ⟨nfm x K q, A.mul_mem (prodPow_mem A x hxA _) (hKA q.2.2)⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨a, ha⟩
    obtain ⟨m, c, hc, rfl⟩ := hgen a ha
    refine ⟨(fun i => ⟨m i % orderOf (x i), Nat.mod_lt _ (orderOf_pos _)⟩, ⟨c, hc⟩), ?_⟩
    apply Subtype.ext
    simp only [Φ, nfm]
    rw [prodPow_mod]
  have hbij : Function.Bijective Φ := by
    apply hsurj.bijective_of_nat_card_le
    rw [Nat.card_prod, Nat.card_pi]
    simpa [Nat.card_fin] using hcard
  refine ⟨hxA, hKA, ?_⟩
  intro a ha
  obtain ⟨⟨m, c⟩, hq⟩ := hsurj ⟨a, ha⟩
  have hq' : nfm x K (m, c) = a := congrArg Subtype.val hq
  refine ⟨(fun i => (m i : ℕ), (c : G)), ⟨fun i => (m i).2, c.2, hq'.symm⟩, ?_⟩
  rintro ⟨m', c'⟩ ⟨hm', hc', hmc'⟩
  have : Φ (fun i => ⟨m' i, hm' i⟩, ⟨c', hc'⟩) = Φ (m, c) := by
    apply Subtype.ext
    exact hmc'.symm.trans hq'.symm
  have h2 := hbij.1 this
  simp only [Prod.mk.injEq] at h2
  obtain ⟨h3, h4⟩ := h2
  simp only [Prod.mk.injEq]
  refine ⟨?_, congrArg Subtype.val h4⟩
  funext i
  exact congrArg Fin.val (congrFun h3 i)

lemma exists_decomp [Finite G] (A : Subgroup G) :
    ∃ r : ℕ, ∃ e : Fin r → G, DecompWith A e ⊥ := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let u : (i : ι) → ((i : ι) → Multiplicative (ZMod (n i))) :=
    fun i => Pi.mulSingle i (Multiplicative.ofAdd 1)
  let e : Fin (Fintype.card ι) → G := fun j => ((φ.symm (u (σ.symm j)) : A) : G)
  have hord : ∀ i, orderOf (u i) = n i := by
    intro i
    simp only [u]
    rw [orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hord' : ∀ j, orderOf (e j) = n (σ.symm j) := by
    intro j
    simp only [e]
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hord]
  refine ⟨Fintype.card ι, e, ?_⟩
  apply decomp_of_card
  · intro j; exact (φ.symm _).2
  · exact bot_le
  · intro a ha
    refine ⟨fun j => (Multiplicative.toAdd (φ ⟨a, ha⟩ (σ.symm j))).val, 1,
      Subgroup.one_mem _, ?_⟩
    rw [mul_one, prodPow_eq_prod]
    have key : ∏ j, (φ.symm (u (σ.symm j))) ^
        ((Multiplicative.toAdd (φ ⟨a, ha⟩ (σ.symm j))).val) = ⟨a, ha⟩ := by
      apply φ.injective
      rw [map_prod]
      simp only [map_pow, MulEquiv.apply_symm_apply]
      rw [Equiv.prod_comp σ.symm (fun i => (u i) ^ ((Multiplicative.toAdd (φ ⟨a, ha⟩ i)).val))]
      funext i₀
      rw [Finset.prod_apply, Finset.prod_eq_single i₀]
      · simp only [u, Pi.pow_apply, Pi.mulSingle_eq_same]
        have : NeZero (n i₀) := ⟨by have := hn i₀; omega⟩
        rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
        rfl
      · intro i _ hi
        simp only [u, Pi.pow_apply]
        rw [Pi.mulSingle_eq_of_ne' hi, one_pow]
      · simp
    have h2 := congrArg (fun z : A => (z : G)) key
    push_cast at h2
    exact h2.symm
  · rw [Subgroup.card_bot, mul_one]
    have hA : Nat.card A = ∏ i, n i := by
      rw [Nat.card_congr φ.toEquiv, Nat.card_pi]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (n i)) ≃ ZMod (n i)),
        Nat.card_zmod]
    rw [hA, Finset.prod_congr rfl (fun j _ => hord' j), Equiv.prod_comp σ.symm n]

end Comm

lemma exists_decomp_of_comm {Q : Type*} [Group Q] [Finite Q] (A : Subgroup Q)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ∃ r : ℕ, ∃ e : Fin r → Q, DecompWith A e ⊥ := by
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (hA a a.2 b b.2) }
  obtain ⟨r, e, he⟩ := exists_decomp (⊤ : Subgroup A)
  refine ⟨r, fun i => (e i : Q), ?_⟩
  have := decomp_map A.subtype A.subtype_injective he
  rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype, Subgroup.map_bot] at this

lemma exists_of_abRank {Q : Type*} [Group Q] [Finite Q] (A : Subgroup Q)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {k : ℕ} (hk : abRank A = k) :
    ∃ x : Fin k → Q, DecompWith A x ⊥ := by
  subst hk
  obtain ⟨r, e, he⟩ := exists_decomp_of_comm A hA
  exact Nat.sInf_mem (s := {k | ∃ x : Fin k → Q, DecompWith A x ⊥}) ⟨r, e, he⟩

/-! ### Normal-form exponents -/

section GSide
variable {Q : Type*} [Group Q] {k k' : ℕ} (g : Fin (k + k') → Q) (t : Fin (k + k') → ℕ)

lemma nfExps_spec
    (hZ : DecompWith (Subgroup.center Q) (fun i => g (Fin.castAdd k' i)) ⊥)
    (hQ : DecompWith ⊤ (fun j => tl (g (Fin.natAdd k j))) ⊥)
    (ht1 : ∀ i, t (Fin.castAdd k' i) = orderOf (g (Fin.castAdd k' i)))
    (ht2 : ∀ j, t (Fin.natAdd k j) = orderOf (tl (g (Fin.natAdd k j)))) (x : Q) :
    (∀ i, nfExps g t x i < t i) ∧ x = prodPow g (nfExps g t x) := by
  obtain ⟨m, hm, -⟩ := nf_unique g t hZ hQ ht1 ht2 x
  have hex : ∃ m : Fin (k + k') → ℕ, (∀ i, m i < t i) ∧ x = prodPow g m := ⟨m, hm⟩
  unfold nfExps
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma nfExps_eq
    (hZ : DecompWith (Subgroup.center Q) (fun i => g (Fin.castAdd k' i)) ⊥)
    (hQ : DecompWith ⊤ (fun j => tl (g (Fin.natAdd k j))) ⊥)
    (ht1 : ∀ i, t (Fin.castAdd k' i) = orderOf (g (Fin.castAdd k' i)))
    (ht2 : ∀ j, t (Fin.natAdd k j) = orderOf (tl (g (Fin.natAdd k j)))) {x : Q}
    {m : Fin (k + k') → ℕ} (hm : ∀ i, m i < t i) (hx : x = prodPow g m) :
    nfExps g t x = m := by
  obtain ⟨m0, -, huniq⟩ := nf_unique g t hZ hQ ht1 ht2 x
  rw [huniq m ⟨hm, hx⟩, huniq _ (nfExps_spec g t hZ hQ ht1 ht2 x)]

end GSide

/-! ### The hypotheses of the converse direction, bundled -/

structure Hyp {Q Q' : Type*} [Group Q] [Group Q'] {k k' : ℕ} (g : Fin (k + k') → Q)
    (h : Fin (k + k') → Q') (t : Fin (k + k') → ℕ) : Prop where
  zG : DecompWith (Subgroup.center Q) (fun i => g (Fin.castAdd k' i)) ⊥
  zH : DecompWith (Subgroup.center Q') (fun i => h (Fin.castAdd k' i)) ⊥
  qG : DecompWith ⊤ (fun j => tl (g (Fin.natAdd k j))) ⊥
  qH : DecompWith ⊤ (fun j => tl (h (Fin.natAdd k j))) ⊥
  t1 : ∀ i, t (Fin.castAdd k' i) = orderOf (g (Fin.castAdd k' i))
  t2 : ∀ j, t (Fin.natAdd k j) = orderOf (tl (g (Fin.natAdd k j)))
  t1' : ∀ i, t (Fin.castAdd k' i) = orderOf (h (Fin.castAdd k' i))
  t2' : ∀ j, t (Fin.natAdd k j) = orderOf (tl (h (Fin.natAdd k j)))
  cG : ∀ u v : Q, ⁅u, v⁆ ∈ Subgroup.center Q
  cH : ∀ u v : Q', ⁅u, v⁆ ∈ Subgroup.center Q'
  a3 : ∀ j : Fin k', nfMap g h t (g (Fin.natAdd k j) ^ t (Fin.natAdd k j)) =
    nfMap g h t (g (Fin.natAdd k j)) ^ t (Fin.natAdd k j)
  b3 : ∀ i j : Fin (k + k'), nfMap g h t ⁅g i, g j⁆ = ⁅nfMap g h t (g i), nfMap g h t (g j)⁆

section Main
variable {Q Q' : Type*} [Group Q] [Group Q'] [Finite Q] [Finite Q'] {k k' : ℕ}
  {g : Fin (k + k') → Q} {h : Fin (k + k') → Q'} {t : Fin (k + k') → ℕ}

lemma Hyp.t_pos (H : Hyp g h t) (i : Fin (k + k')) : 0 < t i := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [H.t1]; exact orderOf_pos _
  · rw [H.t2]; exact orderOf_pos _

lemma Hyp.spec (H : Hyp g h t) (x : Q) :
    (∀ i, nfExps g t x i < t i) ∧ x = prodPow g (nfExps g t x) :=
  nfExps_spec g t H.zG H.qG H.t1 H.t2 x

lemma Hyp.nfMap_prodPow (H : Hyp g h t) {m : Fin (k + k') → ℕ} (hm : ∀ i, m i < t i) :
    nfMap g h t (prodPow g m) = prodPow h m := by
  unfold nfMap
  rw [nfExps_eq g t H.zG H.qG H.t1 H.t2 hm rfl]

lemma Hyp.split (H : Hyp g h t) (α : Fin k → ℕ) (β : Fin k' → ℕ)
    (hα : ∀ i, α i < t (Fin.castAdd k' i)) (hβ : ∀ j, β j < t (Fin.natAdd k j)) :
    nfMap g h t (prodPow (fun i => g (Fin.castAdd k' i)) α *
      prodPow (fun j => g (Fin.natAdd k j)) β) =
      prodPow (fun i => h (Fin.castAdd k' i)) α * prodPow (fun j => h (Fin.natAdd k j)) β := by
  have e1 : prodPow (fun i => g (Fin.castAdd k' i)) α * prodPow (fun j => g (Fin.natAdd k j)) β =
      prodPow g (Fin.append α β) := by
    rw [prodPow_add_split]; simp only [Fin.append_left, Fin.append_right]
  have e2 : prodPow (fun i => h (Fin.castAdd k' i)) α * prodPow (fun j => h (Fin.natAdd k j)) β =
      prodPow h (Fin.append α β) := by
    rw [prodPow_add_split]; simp only [Fin.append_left, Fin.append_right]
  rw [e1, e2, H.nfMap_prodPow]
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact hα i
  · rw [Fin.append_right]; exact hβ j

lemma Hyp.nf (H : Hyp g h t) (x : Q) : ∃ α : Fin k → ℕ, ∃ β : Fin k' → ℕ,
    (∀ i, α i < t (Fin.castAdd k' i)) ∧ (∀ j, β j < t (Fin.natAdd k j)) ∧
    x = prodPow (fun i => g (Fin.castAdd k' i)) α * prodPow (fun j => g (Fin.natAdd k j)) β := by
  obtain ⟨hlt, hx⟩ := H.spec x
  exact ⟨fun i => nfExps g t x (Fin.castAdd k' i), fun j => nfExps g t x (Fin.natAdd k j),
    fun i => hlt _, fun j => hlt _, hx.trans (prodPow_add_split _ _)⟩

lemma Hyp.central (H : Hyp g h t) {w : Q} (hw : w ∈ Subgroup.center Q) :
    ∃ α : Fin k → ℕ, (∀ i, α i < t (Fin.castAdd k' i)) ∧
      w = prodPow (fun i => g (Fin.castAdd k' i)) α ∧
      nfMap g h t w = prodPow (fun i => h (Fin.castAdd k' i)) α := by
  obtain ⟨⟨α, c⟩, ⟨hα, hc, hwα⟩, -⟩ := H.zG.2.2 w hw
  simp only at hα hc hwα
  rw [Subgroup.mem_bot.mp hc, mul_one] at hwα
  have hα' : ∀ i, α i < t (Fin.castAdd k' i) := fun i => by rw [H.t1]; exact hα i
  refine ⟨α, hα', hwα, ?_⟩
  have := H.split α (fun _ => 0) hα' (fun j => H.t_pos _)
  rw [prodPow_zero', prodPow_zero', mul_one, mul_one, ← hwα] at this
  exact this

lemma Hyp.central_mul (H : Hyp g h t) {w : Q} (hw : w ∈ Subgroup.center Q) (β : Fin k' → ℕ)
    (hβ : ∀ j, β j < t (Fin.natAdd k j)) :
    nfMap g h t (w * prodPow (fun j => g (Fin.natAdd k j)) β) =
      nfMap g h t w * prodPow (fun j => h (Fin.natAdd k j)) β := by
  obtain ⟨α, hα, rfl, hF⟩ := H.central hw
  rw [hF, H.split α β hα hβ]

lemma Hyp.central_mem (H : Hyp g h t) {w : Q} (hw : w ∈ Subgroup.center Q) :
    nfMap g h t w ∈ Subgroup.center Q' := by
  obtain ⟨α, -, -, hF⟩ := H.central hw
  rw [hF]; exact prodPow_mem _ _ H.zH.1 α

lemma Hyp.central_mul_central (H : Hyp g h t) {w w' : Q} (hw : w ∈ Subgroup.center Q)
    (hw' : w' ∈ Subgroup.center Q) :
    nfMap g h t (w * w') = nfMap g h t w * nfMap g h t w' := by
  obtain ⟨α, hα, rfl, hF⟩ := H.central hw
  obtain ⟨α', hα', rfl, hF'⟩ := H.central hw'
  rw [hF, hF']
  have hord : ∀ i, orderOf (g (Fin.castAdd k' i)) = orderOf (h (Fin.castAdd k' i)) :=
    fun i => (H.t1 i).symm.trans (H.t1' i)
  have e1 : prodPow (fun i => g (Fin.castAdd k' i))
      (fun i => (α + α') i % orderOf (g (Fin.castAdd k' i))) =
      prodPow (fun i => g (Fin.castAdd k' i)) α * prodPow (fun i => g (Fin.castAdd k' i)) α' := by
    rw [prodPow_mod, prodPow_add_central _ H.zG.1]
  have e2 : prodPow (fun i => h (Fin.castAdd k' i))
      (fun i => (α + α') i % orderOf (g (Fin.castAdd k' i))) =
      prodPow (fun i => h (Fin.castAdd k' i)) α * prodPow (fun i => h (Fin.castAdd k' i)) α' := by
    have : (fun i => (α + α') i % orderOf (g (Fin.castAdd k' i))) =
        (fun i => (α + α') i % orderOf (h (Fin.castAdd k' i))) := funext fun i => by rw [hord i]
    rw [this, prodPow_mod, prodPow_add_central _ H.zH.1]
  have := H.split (fun i => (α + α') i % orderOf (g (Fin.castAdd k' i))) (fun _ => 0)
    (fun i => by rw [H.t1]; exact Nat.mod_lt _ (orderOf_pos _)) (fun j => H.t_pos _)
  rw [prodPow_zero', prodPow_zero', mul_one, mul_one, e1, e2] at this
  exact this

lemma Hyp.map_one (H : Hyp g h t) : nfMap g h t 1 = 1 := by
  have := H.split (fun _ => 0) (fun _ => 0) (fun i => H.t_pos _) (fun j => H.t_pos _)
  simpa [prodPow_zero'] using this

lemma Hyp.central_pow (H : Hyp g h t) {w : Q} (hw : w ∈ Subgroup.center Q) (n : ℕ) :
    nfMap g h t (w ^ n) = nfMap g h t w ^ n := by
  induction n with
  | zero => simp [H.map_one]
  | succ n ih => rw [pow_succ, H.central_mul_central (Subgroup.pow_mem _ hw n) hw, ih, pow_succ]

lemma Hyp.central_prodPow (H : Hyp g h t) {n : ℕ} (c : Fin n → Q)
    (hc : ∀ l, c l ∈ Subgroup.center Q) (β : Fin n → ℕ) :
    nfMap g h t (prodPow c β) = prodPow (fun l => nfMap g h t (c l)) β := by
  induction n with
  | zero => simp [prodPow_zero_len, H.map_one]
  | succ n ih =>
    rw [prodPow_succ, prodPow_succ (fun l => nfMap g h t (c l)),
      H.central_mul_central (Subgroup.pow_mem _ (hc 0) _) (prodPow_mem _ _ (fun l => hc _) _),
      H.central_pow (hc 0), ih (fun l => c l.succ) (fun l => hc _)]

lemma Hyp.central_mul_any (H : Hyp g h t) {w : Q} (hw : w ∈ Subgroup.center Q) (x : Q) :
    nfMap g h t (w * x) = nfMap g h t w * nfMap g h t x := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := H.nf x
  have hz : prodPow (fun i => g (Fin.castAdd k' i)) α ∈ Subgroup.center Q :=
    prodPow_mem _ _ H.zG.1 α
  rw [← mul_assoc, H.central_mul (Subgroup.mul_mem _ hw hz) β hβ, H.central_mul_central hw hz,
    H.central_mul hz β hβ, mul_assoc]

lemma Hyp.gen (H : Hyp g h t) (i : Fin (k + k')) (hi : 1 < t i) : nfMap g h t (g i) = h i := by
  have hm : ∀ l, (Pi.single i 1 : Fin (k + k') → ℕ) l < t l := by
    intro l
    by_cases hl : l = i
    · subst hl; simpa using hi
    · rw [Pi.single_eq_of_ne hl]; exact H.t_pos l
  have := H.nfMap_prodPow hm
  rwa [prodPow_single, prodPow_single] at this

lemma Hyp.comm (H : Hyp g h t) (β : Fin k' → ℕ) (hβ : ∀ j, β j < t (Fin.natAdd k j)) (j : Fin k')
    (hj : 1 < t (Fin.natAdd k j)) :
    nfMap g h t ⁅prodPow (fun l => g (Fin.natAdd k l)) β, g (Fin.natAdd k j)⁆ =
      ⁅prodPow (fun l => h (Fin.natAdd k l)) β, h (Fin.natAdd k j)⁆ := by
  rw [comm_prodPow H.cG, comm_prodPow H.cH, H.central_prodPow _ (fun l => H.cG _ _)]
  apply prodPow_congr
  intro l hl
  have hl1 : 1 < t (Fin.natAdd k l) := by have := hβ l; omega
  rw [H.b3, H.gen _ hl1, H.gen _ hj]

lemma Hyp.mul_b (H : Hyp g h t) (j : Fin k') (hj : 1 < t (Fin.natAdd k j)) (x : Q) :
    nfMap g h t (x * g (Fin.natAdd k j)) = nfMap g h t x * h (Fin.natAdd k j) := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := H.nf x
  have hwc : prodPow (fun i => g (Fin.castAdd k' i)) α ∈ Subgroup.center Q :=
    prodPow_mem _ _ H.zG.1 α
  have hβR_lt : ∀ l, (fun l => if j < l then β l else 0) l < t (Fin.natAdd k l) := by
    intro l; simp only; split_ifs
    · exact hβ l
    · exact H.t_pos _
  have hpushG : prodPow (fun l => g (Fin.natAdd k l)) β * g (Fin.natAdd k j) =
      ⁅prodPow (fun l => g (Fin.natAdd k l)) (fun l => if j < l then β l else 0),
        g (Fin.natAdd k j)⁆ *
        prodPow (fun l => g (Fin.natAdd k l)) (Function.update β j (β j + 1)) :=
    push H.cG (fun l => g (Fin.natAdd k l)) β j
  have hpushH : prodPow (fun l => h (Fin.natAdd k l)) β * h (Fin.natAdd k j) =
      ⁅prodPow (fun l => h (Fin.natAdd k l)) (fun l => if j < l then β l else 0),
        h (Fin.natAdd k j)⁆ *
        prodPow (fun l => h (Fin.natAdd k l)) (Function.update β j (β j + 1)) :=
    push H.cH (fun l => h (Fin.natAdd k l)) β j
  have hcomm := H.comm _ hβR_lt j hj
  have hcen := H.cG (prodPow (fun l => g (Fin.natAdd k l)) (fun l => if j < l then β l else 0))
    (g (Fin.natAdd k j))
  rw [H.central_mul hwc β hβ, mul_assoc (nfMap g h t _), hpushH,
    mul_assoc (prodPow (fun i => g (Fin.castAdd k' i)) α), hpushG,
    ← mul_assoc (prodPow (fun i => g (Fin.castAdd k' i)) α)]
  rcases Nat.lt_or_ge (β j + 1) (t (Fin.natAdd k j)) with hlt | hge
  · have hβ' : ∀ l, Function.update β j (β j + 1) l < t (Fin.natAdd k l) := by
      intro l
      by_cases hl : l = j
      · subst hl; rw [Function.update_self]; exact hlt
      · rw [Function.update_of_ne hl]; exact hβ l
    rw [H.central_mul (Subgroup.mul_mem _ hwc hcen) _ hβ', H.central_mul_central hwc hcen, hcomm,
      mul_assoc]
  · have heq : β j + 1 = t (Fin.natAdd k j) := le_antisymm (hβ j) hge
    have hbt : g (Fin.natAdd k j) ^ t (Fin.natAdd k j) ∈ Subgroup.center Q := by
      rw [← tl_eq_one_iff, tl_pow, H.t2, pow_orderOf_eq_one]
    have hbt' : h (Fin.natAdd k j) ^ t (Fin.natAdd k j) ∈ Subgroup.center Q' := by
      rw [← tl_eq_one_iff, tl_pow, H.t2', pow_orderOf_eq_one]
    have hβ0 : ∀ l, Function.update β j 0 l < t (Fin.natAdd k l) := by
      intro l
      by_cases hl : l = j
      · subst hl; rw [Function.update_self]; exact H.t_pos _
      · rw [Function.update_of_ne hl]; exact hβ l
    have hF3 : nfMap g h t (g (Fin.natAdd k j) ^ t (Fin.natAdd k j)) =
        h (Fin.natAdd k j) ^ t (Fin.natAdd k j) := by
      rw [H.a3 j, H.gen _ hj]
    rw [heq, wrap (fun l => g (Fin.natAdd k l)) β j _ hbt,
      wrap (fun l => h (Fin.natAdd k l)) β j _ hbt']
    rw [← mul_assoc (prodPow (fun i => g (Fin.castAdd k' i)) α * _),
      H.central_mul (Subgroup.mul_mem _ (Subgroup.mul_mem _ hwc hcen) hbt) _ hβ0,
      H.central_mul_central (Subgroup.mul_mem _ hwc hcen) hbt, H.central_mul_central hwc hcen,
      hcomm, hF3]
    simp only [mul_assoc]

lemma Hyp.mul_central (H : Hyp g h t) {w : Q} (hw : w ∈ Subgroup.center Q) (x : Q) :
    nfMap g h t (x * w) = nfMap g h t x * nfMap g h t w := by
  rw [← central_comm hw x, H.central_mul_any hw, central_comm (H.central_mem hw)]

lemma Hyp.mul_gen (H : Hyp g h t) (i : Fin (k + k')) (x : Q) :
    nfMap g h t (x * g i) = nfMap g h t x * nfMap g h t (g i) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · exact H.mul_central (H.zG.1 i) x
  · by_cases hj : 1 < t (Fin.natAdd k j)
    · rw [H.mul_b j hj, H.gen _ hj]
    · have h1 : t (Fin.natAdd k j) = 1 := by have := H.t_pos (Fin.natAdd k j); omega
      have hc : g (Fin.natAdd k j) ∈ Subgroup.center Q := by
        rw [← tl_eq_one_iff, ← orderOf_eq_one_iff, ← H.t2, h1]
      exact H.mul_central hc x

lemma Hyp.map_mul (H : Hyp g h t) (x y : Q) :
    nfMap g h t (x * y) = nfMap g h t x * nfMap g h t y := by
  have hy : y ∈ Submonoid.closure (Set.range g) := by
    obtain ⟨-, hy'⟩ := H.spec y
    rw [hy']
    exact prodPow_mem_submonoid (Submonoid.closure (Set.range g)) g
      (fun i => Submonoid.subset_closure (Set.mem_range_self i)) _
  induction hy using Submonoid.closure_induction generalizing x with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact H.mul_gen i x
  | one => rw [mul_one, H.map_one, mul_one]
  | mul y z _ _ ihy ihz => rw [← mul_assoc, ihz, ihy, ihz y, mul_assoc]

lemma Hyp.injective (H : Hyp g h t) : Function.Injective (nfMap g h t) := by
  intro x y hxy
  obtain ⟨hx1, hx2⟩ := H.spec x
  obtain ⟨hy1, hy2⟩ := H.spec y
  obtain ⟨m0, -, huniq⟩ := nf_unique h t H.zH H.qH H.t1' H.t2' (nfMap g h t x)
  have e1 := huniq (nfExps g t x) ⟨hx1, rfl⟩
  have e2 := huniq (nfExps g t y) ⟨hy1, hxy⟩
  calc x = prodPow g (nfExps g t x) := hx2
    _ = prodPow g (nfExps g t y) := by rw [e1, e2]
    _ = y := hy2.symm

lemma Hyp.surjective (H : Hyp g h t) : Function.Surjective (nfMap g h t) := by
  intro y
  obtain ⟨m, ⟨hm, hy⟩, -⟩ := nf_unique h t H.zH H.qH H.t1' H.t2' y
  exact ⟨prodPow g m, by rw [H.nfMap_prodPow hm, hy]⟩

theorem partB (H : Hyp g h t) : ∃ φ : Q ≃* Q', ∀ x, φ x = nfMap g h t x :=
  ⟨MulEquiv.ofBijective (MonoidHom.mk' (nfMap g h t) H.map_mul) ⟨H.injective, H.surjective⟩,
    fun _ => rfl⟩

end Main

lemma hyp_of_CPConds {p : ℕ} {Q Q' : Type*} [Group Q] [Group Q'] [Finite Q] [Finite Q']
    (hG : IsPGroupClass2 p Q) (hH : IsPGroupClass2 p Q') {k k' : ℕ} (g : Fin (k + k') → Q)
    (h : Fin (k + k') → Q') (hC : CPConds k k' g h) : Hyp g h (tvec k k' g) := by
  obtain ⟨⟨hZG, hZH, hordZ⟩, ⟨hQG, hQH, hordQ⟩, h3a, h3b⟩ := hC
  exact {
    zG := hZG, zH := hZH, qG := hQG, qH := hQH,
    t1 := tvec_castAdd g, t2 := tvec_natAdd g,
    t1' := fun i => (tvec_castAdd g i).trans (hordZ i),
    t2' := fun j => (tvec_natAdd g j).trans (hordQ j),
    cG := comm_central_of_class2 hG, cH := comm_central_of_class2 hH,
    a3 := h3a, b3 := h3b }

theorem partA {p : ℕ} {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroupClass2 p G) (k k' : ℕ) (hZG : abRank (Subgroup.center G) = k)
    (hQG : abRank (⊤ : Subgroup (Qt G)) = k') (φ : G ≃* H) :
    ∃ (g : Fin (k + k') → G) (h : Fin (k + k') → H), CPConds k k' g h := by
  obtain ⟨a, ha⟩ := exists_of_abRank (Subgroup.center G)
    (fun x hx y _ => (Subgroup.mem_center_iff.mp hx y).symm) hZG
  obtain ⟨y, hy⟩ := exists_of_abRank (⊤ : Subgroup (Qt G))
    (fun x _ z _ => qt_comm (comm_central_of_class2 hG) x z) hQG
  choose b hb using fun j => QuotientGroup.mk_surjective (y j)
  obtain ⟨g, hga, hgb⟩ : ∃ g : Fin (k + k') → G, (∀ i, g (Fin.castAdd k' i) = a i) ∧
      ∀ j, g (Fin.natAdd k j) = b j :=
    ⟨Fin.append a b, Fin.append_left a b, Fin.append_right a b⟩
  have hZ : DecompWith (Subgroup.center G) (fun i => g (Fin.castAdd k' i)) ⊥ := by
    have : (fun i => g (Fin.castAdd k' i)) = a := funext hga
    rw [this]; exact ha
  have hQ : DecompWith ⊤ (fun j => tl (g (Fin.natAdd k j))) ⊥ := by
    have : (fun j => tl (g (Fin.natAdd k j))) = y := funext fun j => by rw [hgb]; exact hb j
    rw [this]; exact hy
  have hcen : (Subgroup.center G).map (φ : G →* H) = Subgroup.center H := map_center_equiv φ
  let ψ : Qt G ≃* Qt H := QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) φ hcen
  have hψ : ∀ x : G, ψ (tl x) = tl (φ x) := fun x => rfl
  refine ⟨g, fun i => φ (g i), ?_⟩
  have hf : ∀ x, nfMap g (fun i => φ (g i))
      (fun i => if i.val < k then orderOf (g i) else orderOf (tl (g i))) x = φ x := by
    intro x
    obtain ⟨-, hx⟩ := nfExps_spec g (fun i => if i.val < k then orderOf (g i) else orderOf (tl (g i)))
      hZ hQ (tvec_castAdd g) (tvec_natAdd g) x
    unfold nfMap
    have := map_prodPow (φ : G →* H) g
      (nfExps g (fun i => if i.val < k then orderOf (g i) else orderOf (tl (g i))) x)
    exact this.symm.trans (congrArg φ hx.symm)
  dsimp only [CPConds]
  refine ⟨⟨hZ, ?_, fun i => (MulEquiv.orderOf_eq φ _).symm⟩, ⟨hQ, ?_, fun j => ?_⟩, ?_, ?_⟩
  · have := decomp_map (φ : G →* H) φ.injective hZ
    rw [hcen, Subgroup.map_bot] at this
    exact this
  · have := decomp_map (ψ : Qt G →* Qt H) ψ.injective hQ
    rw [Subgroup.map_bot, Subgroup.map_top_of_surjective (ψ : Qt G →* Qt H) ψ.surjective] at this
    exact this
  · rw [← hψ, MulEquiv.orderOf_eq]
  · intro i
    rw [hf, hf, map_pow]
  · intro i j
    rw [hf, hf, hf, map_commutatorElement]

end P2M_6160be91

theorem solution {p : ℕ} (hp : p.Prime) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroupClass2 p G) (hH : IsPGroupClass2 p H) (k k' : ℕ)
    (hZG : abRank (Subgroup.center G) = k) (hZH : abRank (Subgroup.center H) = k)
    (hQG : abRank (⊤ : Subgroup (Qt G)) = k') (hQH : abRank (⊤ : Subgroup (Qt H)) = k') :
    (Nonempty (G ≃* H) ↔
      ∃ (g : Fin (k + k') → G) (h : Fin (k + k') → H), CPConds k k' g h) ∧
    ∀ (g : Fin (k + k') → G) (h : Fin (k + k') → H), CPConds k k' g h →
      ∃ φ : G ≃* H, ∀ x : G,
        φ x = nfMap g h (fun i => if i.val < k then orderOf (g i) else orderOf (tl (g i))) x := by
  have hB : ∀ (g : Fin (k + k') → G) (h : Fin (k + k') → H), CPConds k k' g h →
      ∃ φ : G ≃* H, ∀ x : G,
        φ x = nfMap g h (fun i => if i.val < k then orderOf (g i) else orderOf (tl (g i))) x :=
    fun g h hC => P2M_6160be91.partB (P2M_6160be91.hyp_of_CPConds hG hH g h hC)
  refine ⟨⟨fun ⟨φ⟩ => P2M_6160be91.partA hG k k' hZG hQG φ, ?_⟩, hB⟩
  rintro ⟨g, h, hC⟩
  obtain ⟨φ, -⟩ := hB g h hC
  exact ⟨φ⟩
