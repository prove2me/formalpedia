-- Prove2me | solution 1 for ProperEqExtensive.Sec21.expectation_info_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:01:16.827026+00:00
-- url     : https://prove2.me/submissions/8d0c5131-7973-4f95-bc7c-0472e2c60a79

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

noncomputable section

/-- Hypercube vertices `{0,1}^d ⊂ ℝ^d`. -/
abbrev cubeV (d : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0)

def oneI {d : ℕ} (i : Fin d) : Fin (d + d + 1) := (Fin.castAdd d i).succ
def zeroI {d : ℕ} (i : Fin d) : Fin (d + d + 1) := (Fin.natAdd d i).succ

def decH (d : ℕ) : Fin (d + d + 1) → Option (Fin d) :=
  Fin.cons none (Fin.append (fun i => some i) (fun i => some i))

@[simp] lemma decH_zero (d : ℕ) : decH d 0 = none := rfl
@[simp] lemma decH_one {d : ℕ} (i : Fin d) : decH d (oneI i) = some i := by
  simp [decH, oneI]
@[simp] lemma decH_zeroI {d : ℕ} (i : Fin d) : decH d (zeroI i) = some i := by
  simp only [decH, zeroI, Fin.cons_succ, Fin.append_right]

lemma cases3 {d : ℕ} {P : Fin (d + d + 1) → Prop} (h0 : P 0) (h1 : ∀ i, P (oneI i))
    (h2 : ∀ i, P (zeroI i)) : ∀ σ, P σ := by
  intro σ
  refine Fin.cases h0 (fun τ => ?_) σ
  refine Fin.addCases (fun i => h1 i) (fun i => h2 i) τ

def depthH (d : ℕ) : Fin (d + d + 1) → ℕ := Fin.cons 0 (fun _ => 1)

abbrev cube (d : ℕ) : TFDP where
  m := d + d + 1
  k := d
  root := 0
  parent := fun _ => 0
  dec := decH d
  dec_eq_none_iff := by
    refine cases3 (by simp) (fun i => ?_) (fun i => ?_)
    · simp only [decH_one, reduceCtorEq, false_iff]; exact Fin.succ_ne_zero _
    · simp only [decH_zeroI, reduceCtorEq, false_iff]; exact Fin.succ_ne_zero _
  actions_nonempty := fun j => ⟨oneI j, decH_one j⟩
  depth := depthH d
  depth_lt := by
    refine cases3 (fun j h => by simp at h) (fun i j _ => ?_) (fun i j _ => ?_)
    · simp [depthH, oneI]
    · simp [depthH, zeroI]

lemma oneI_ne_zeroI {d : ℕ} (j : Fin d) : oneI j ≠ zeroI j := by
  intro h
  have := congrArg Fin.val h
  simp [oneI, zeroI] at this
  exact absurd j.isLt (by omega)

lemma decH_iff {d : ℕ} (j : Fin d) :
    ∀ σ, decH d σ = some j ↔ σ = oneI j ∨ σ = zeroI j := by
  refine cases3 ?_ (fun i => ?_) (fun i => ?_)
  · simp only [decH_zero, reduceCtorEq, false_iff]
    rintro (h | h) <;> exact Fin.succ_ne_zero _ h.symm
  · rw [decH_one, Option.some.injEq]
    constructor
    · rintro rfl; left; rfl
    · rintro (h | h)
      · have := congrArg Fin.val h; simp [oneI] at this; exact Fin.ext this
      · have := congrArg Fin.val h; simp [oneI, zeroI] at this; omega
  · rw [decH_zeroI, Option.some.injEq]
    constructor
    · rintro rfl; right; rfl
    · rintro (h | h)
      · have := congrArg Fin.val h; simp [oneI, zeroI] at this; omega
      · have := congrArg Fin.val h; simp [zeroI] at this; exact Fin.ext (by omega)

lemma acts_eq {d : ℕ} (j : Fin d) : (cube d).acts j = {oneI j, zeroI j} := by
  ext σ
  simp only [TFDP.acts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact decH_iff j σ

lemma seq_mem {d : ℕ} (y : Fin (d + d + 1) → ℝ) :
    y ∈ (cube d).seqPoly ↔ y 0 = 1 ∧ (∀ j, y 0 = y (oneI j) + y (zeroI j)) ∧ ∀ σ, 0 ≤ y σ := by
  unfold TFDP.seqPoly
  simp only [Set.mem_setOf_eq, acts_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => by rw [h2 j, Finset.sum_pair (oneI_ne_zeroI j)], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => by rw [h2 j, Finset.sum_pair (oneI_ne_zeroI j)], h3⟩

/-- The lift of `v ∈ ℝ^d` to the sequence form: root `1`, `(i:1) ↦ v i`, `(i:0) ↦ 1 - v i`. -/
def lift {d : ℕ} (v : Fin d → ℝ) : Fin (d + d + 1) → ℝ := Fin.cons 1 (Fin.append v (1 - v))

@[simp] lemma lift_zero {d : ℕ} (v : Fin d → ℝ) : lift v 0 = 1 := rfl
@[simp] lemma lift_one {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : lift v (oneI i) = v i := by
  simp [lift, oneI]
@[simp] lemma lift_zeroI {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : lift v (zeroI i) = 1 - v i := by
  simp only [lift, zeroI, Fin.cons_succ, Fin.append_right, Pi.sub_apply, Pi.one_apply]

lemma sum3 {d : ℕ} (f : Fin (d + d + 1) → ℝ) :
    ∑ σ, f σ = f 0 + ∑ i, f (oneI i) + ∑ i, f (zeroI i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [oneI, zeroI]
  ring

lemma lift_mem {d : ℕ} (v : Fin d → ℝ) (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ 1) :
    lift v ∈ (cube d).seqPoly := by
  rw [seq_mem]
  refine ⟨rfl, fun j => by simp, ?_⟩
  refine cases3 (by simp) (fun i => by simp [h0]) (fun i => by simp [h1])

/-- The utility vector on sequences. -/
def uL {d : ℕ} (u : Fin d → ℝ) : Fin (d + d + 1) → ℝ := Fin.cons 0 (Fin.append u 0)

@[simp] lemma uL_zero {d : ℕ} (u : Fin d → ℝ) : uL u 0 = 0 := rfl
@[simp] lemma uL_one {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : uL u (oneI i) = u i := by
  simp [uL, oneI]
@[simp] lemma uL_zeroI {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : uL u (zeroI i) = 0 := by
  simp only [uL, zeroI, Fin.cons_succ, Fin.append_right, Pi.zero_apply]

lemma ip_uL {d : ℕ} (u : Fin d → ℝ) (y : Fin (d + d + 1) → ℝ) :
    ip (uL u) y = ∑ i, u i * y (oneI i) := by
  unfold ip; rw [sum3]; simp

lemma ip_lift {d : ℕ} (u v : Fin d → ℝ) : ip (uL u) (lift v) = ip u v := by
  rw [ip_uL]; simp [ip]

lemma pure_eq {d : ℕ} : (cube d).pure = (cubeV d).image lift := by
  ext s
  simp only [TFDP.pure, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' := (seq_mem _).1 hb
    refine ⟨fun i => if b (oneI i) then 1 else 0, ⟨fun i => b (oneI i), rfl⟩, ?_⟩
    funext σ
    revert σ
    refine cases3 ?_ (fun i => ?_) (fun i => ?_)
    · rw [lift_zero]; exact hb'.1.symm
    · rw [lift_one]; rfl
    · rw [lift_zeroI]
      have := hb'.2.1 i
      rw [hb'.1] at this
      have e : (cube d).toReal b (oneI i) = if b (oneI i) then 1 else 0 := rfl
      rw [e] at this
      linarith
  · rintro ⟨v, ⟨b', rfl⟩, rfl⟩
    refine ⟨Fin.cons true (Fin.append b' (fun i => !b' i)), ?_, ?_⟩
    · have : (cube d).toReal (Fin.cons true (Fin.append b' (fun i => !b' i))) =
          lift (fun i => if b' i then (1 : ℝ) else 0) := by
        funext σ
        revert σ
        refine cases3 ?_ (fun i => ?_) (fun i => ?_)
        · simp [TFDP.toReal]
        · rw [lift_one]; simp [TFDP.toReal, oneI]
        · rw [lift_zeroI]; simp only [TFDP.toReal, zeroI, Fin.cons_succ, Fin.append_right]; cases b' i <;> simp
      rw [this]
      apply lift_mem <;> intro i <;> split_ifs <;> norm_num
    · funext σ
      revert σ
      refine cases3 ?_ (fun i => ?_) (fun i => ?_)
      · simp [TFDP.toReal]
      · rw [lift_one]; simp [TFDP.toReal, oneI]
      · rw [lift_zeroI]; simp only [TFDP.toReal, zeroI, Fin.cons_succ, Fin.append_right]; cases b' i <;> simp

lemma lift_inj {d : ℕ} : Function.Injective (lift : (Fin d → ℝ) → _) := by
  intro v w h
  funext i
  have := congrFun h (oneI i)
  simpa using this


open Classical in
theorem sum_ite_single {d : ℕ} {P : Finset (Fin (d + d + 1) → ℝ)} {β : Type} [AddCommMonoid β]
    (a : Fin (d + d + 1) → ℝ) (ha : a ∈ P) (f : (Fin (d + d + 1) → ℝ) → β) :
    ∑ s ∈ P, (if s = a then f s else 0) = f a := by
  rw [Finset.sum_eq_single a (fun b _ hb => if_neg hb) (fun h => absurd ha h), if_pos rfl]

/-- The vertex with first two coordinates `p, q` and zeros elsewhere. -/
def vb {d : ℕ} (p q : Bool) : Fin d → Bool := fun i => if i.val = 0 then p else if i.val = 1 then q else false

def vr {d : ℕ} (p q : Bool) : Fin d → ℝ := fun i => if vb p q i then 1 else 0

lemma vr_mem {d : ℕ} (p q : Bool) : lift (vr (d := d) p q) ∈ (cube d).pure := by
  rw [pure_eq]
  exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨vb p q, Finset.mem_univ _, rfl⟩, rfl⟩

lemma vr_ne {d : ℕ} (hd : 2 ≤ d) (p q p' q' : Bool) (h : (p, q) ≠ (p', q')) :
    lift (vr (d := d) p q) ≠ lift (vr p' q') := by
  intro he
  have he' := lift_inj he
  apply h
  have h0 := congrFun he' ⟨0, by omega⟩
  have h1 := congrFun he' ⟨1, by omega⟩
  simp only [vr, vb] at h0 h1
  cases p <;> cases q <;> cases p' <;> cases q' <;> simp_all

open Classical in
theorem expectation_info_loss' (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : TFDP, T.m = 2 * d + 1 ∧ T.pure.card = 2 ^ d ∧
      ∃ μ₁ μ₂ : (Fin T.m → ℝ) → ℝ, (∀ s, 0 ≤ μ₁ s) ∧ (∀ s, 0 ≤ μ₂ s) ∧
        ∑ s ∈ T.pure, μ₁ s = 1 ∧ ∑ s ∈ T.pure, μ₂ s = 1 ∧
        ∑ s ∈ T.pure, μ₁ s • s = ∑ s ∈ T.pure, μ₂ s • s ∧ ∃ s ∈ T.pure, μ₁ s ≠ μ₂ s := by
  set a := lift (vr (d := d) false false)
  set b := lift (vr (d := d) true true)
  set c := lift (vr (d := d) false true)
  set e := lift (vr (d := d) true false)
  have hab : a ≠ b := vr_ne hd _ _ _ _ (by simp)
  have hce : c ≠ e := vr_ne hd _ _ _ _ (by simp)
  have hac : a ≠ c := vr_ne hd _ _ _ _ (by simp)
  have hae : a ≠ e := vr_ne hd _ _ _ _ (by simp)
  refine ⟨cube d, by simp; omega, ?_, fun s => (if s = a then 1/2 else 0) + (if s = b then 1/2 else 0),
    fun s => (if s = c then 1/2 else 0) + (if s = e then 1/2 else 0),
    fun s => by positivity, fun s => by positivity, ?_, ?_, ?_, ⟨a, vr_mem _ _, ?_⟩⟩
  · rw [pure_eq, Finset.card_image_of_injective _ lift_inj, Finset.card_image_of_injective]
    · simp
    · intro x y h
      funext i
      have := congrFun h i
      by_cases hx : x i <;> by_cases hy : y i <;> simp_all
  · rw [Finset.sum_add_distrib, sum_ite_single a (vr_mem _ _) (fun _ => (1/2 : ℝ)),
      sum_ite_single b (vr_mem _ _) (fun _ => (1/2 : ℝ))]; norm_num
  · rw [Finset.sum_add_distrib, sum_ite_single c (vr_mem _ _) (fun _ => (1/2 : ℝ)),
      sum_ite_single e (vr_mem _ _) (fun _ => (1/2 : ℝ))]; norm_num
  · simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
    rw [sum_ite_single a (vr_mem _ _) (fun s => (1/2 : ℝ) • s),
      sum_ite_single b (vr_mem _ _) (fun s => (1/2 : ℝ) • s),
      sum_ite_single c (vr_mem _ _) (fun s => (1/2 : ℝ) • s),
      sum_ite_single e (vr_mem _ _) (fun s => (1/2 : ℝ) • s)]
    funext σ
    revert σ
    refine cases3 ?_ (fun i => ?_) (fun i => ?_)
    · simp [a, b, c, e]
    · simp only [a, b, c, e, Pi.add_apply, Pi.smul_apply, lift_one, vr, vb, smul_eq_mul]
      split_ifs <;> norm_num
    · simp only [a, b, c, e, Pi.add_apply, Pi.smul_apply, lift_zeroI, vr, vb, smul_eq_mul]
      split_ifs <;> norm_num
  · simp [hab, hac, hae]

end

end ProperEqExtensive.Sec1

open ProperEqExtensive in
theorem solution (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : TFDP, T.m = 2 * d + 1 ∧ T.pure.card = 2 ^ d ∧
      ∃ μ₁ μ₂ : (Fin T.m → ℝ) → ℝ, (∀ s, 0 ≤ μ₁ s) ∧ (∀ s, 0 ≤ μ₂ s) ∧
        ∑ s ∈ T.pure, μ₁ s = 1 ∧ ∑ s ∈ T.pure, μ₂ s = 1 ∧
        ∑ s ∈ T.pure, μ₁ s • s = ∑ s ∈ T.pure, μ₂ s • s ∧ ∃ s ∈ T.pure, μ₁ s ≠ μ₂ s :=
  ProperEqExtensive.Sec1.expectation_info_loss' d hd
