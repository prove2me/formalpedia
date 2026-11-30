-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:05.335116+00:00
-- url     : https://prove2.me/submissions/5fb9e1ed-0292-4249-a2cb-1d5dbd4a08f9

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm

open Classical
noncomputable section
namespace ExtremalForrelation.Nonadaptive.Lemma7Aux
open ExtremalForrelation.Nonadaptive

def PinCons {α : Type*} (S : Finset (α × ZMod 2)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2

lemma card_pins {α : Type*} [Fintype α] (S : Finset (α × ZMod 2)) :
    (Finset.univ.filter (fun h : α → ZMod 2 => ∀ p ∈ S, h p.1 = p.2)).card =
      if PinCons S then 2 ^ (Fintype.card α - (S.image Prod.fst).card) else 0 := by
  set t : α → Finset (ZMod 2) := fun c => Finset.univ.filter (fun b => ∀ p ∈ S, p.1 = c → b = p.2)
  have hset : Finset.univ.filter (fun h : α → ZMod 2 => ∀ p ∈ S, h p.1 = p.2) =
      Fintype.piFinset t := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · intro H c p hp hpc; subst hpc; exact H p hp
    · intro H p hp; exact H p.1 p hp rfl
  rw [hset, Fintype.card_piFinset]
  split_ifs with hc
  · have ht : ∀ c, (t c).card = if c ∈ S.image Prod.fst then 1 else 2 := by
      intro c
      split_ifs with hm
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.card_eq_one]; refine ⟨p.2, ?_⟩
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, t]
        constructor
        · intro H; exact H p hp rfl
        · intro hb q hq hqp; rw [hb]; exact hc p hp q hq hqp.symm
      · have : t c = Finset.univ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, t, iff_true]
          intro p hp hpc
          exact absurd (Finset.mem_image.mpr ⟨p, hp, hpc⟩) hm
        rw [this, Finset.card_univ, ZMod.card]
    simp only [ht]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun c => c ∈ S.image Prod.fst)
    have h2 : Finset.univ.filter (fun c => c ∈ S.image Prod.fst) = S.image Prod.fst := by
      ext c; simp
    rw [h2, Finset.card_univ] at h1
    omega
  · simp only [PinCons, not_forall] at hc
    obtain ⟨p, hp, q, hq, hpq, hne⟩ := hc
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, t] at hb
    exact hne ((hb p hp rfl).symm.trans (hb q hq hpq.symm))

lemma uprob_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uprob P = ((Finset.univ.filter P).card : ℝ) / Fintype.card α := by
  unfold uprob uavg
  congr 1
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : P a <;> simp [h]

lemma uprob_pins {α : Type*} [Fintype α] (S : Finset (α × ZMod 2)) :
    uprob (fun h : α → ZMod 2 => ∀ p ∈ S, h p.1 = p.2) =
      if PinCons S then (2 : ℝ) ^ (-((S.image Prod.fst).card : ℤ)) else 0 := by
  rw [uprob_eq_card, card_pins, Fintype.card_fun, ZMod.card]
  split_ifs
  · have hk : (S.image Prod.fst).card ≤ Fintype.card α := Finset.card_le_univ _
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, Nat.add_sub_cancel_left, zpow_neg, zpow_natCast]
    push_cast
    rw [pow_add]
    field_simp
  · simp

lemma uprob_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) (R : β → Prop) :
    uprob (fun hh : α × β => P hh.1 ∧ R hh.2) = uprob P * uprob R := by
  unfold uprob uavg
  rw [Fintype.card_prod, Fintype.sum_prod_type, div_mul_div_comm, Finset.sum_mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases hP : P a <;> by_cases hR : R b <;> simp [hP, hR]


lemma minBin_mem {n : ℕ} (s : Finset (V n)) (hs : s.Nonempty) : minBin s ∈ s := by
  unfold minBin; rw [dif_pos hs]; exact (s.exists_min_image binVal hs).choose_spec.1

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have h := minBin_mem (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp⟩
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma anchor_spec {n : ℕ} (Q : Finset (V n)) (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W)
    (hc : c ∈ Q.image (fun x => (Submodule.Quotient.mk x : V n ⧸ W))) :
    anchor Q W c ∈ Q ∧ (Submodule.Quotient.mk (anchor Q W c) : V n ⧸ W) = c := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  have h := minBin_mem (Q.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp [hx]⟩
  unfold anchor
  simp only [Finset.mem_filter] at h
  exact h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_zero_left {n : ℕ} (a : V n) : dot 0 a = 0 := by simp [dot]
lemma dot_zero_right {n : ℕ} (a : V n) : dot a 0 = 0 := by simp [dot]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma add_self' {n : ℕ} (a : V n) : a + a = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a k = x; fin_cases x <;> rfl

lemma mk_eq_iff_add_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (x y : V n) :
    (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk y ↔ x + y ∈ W := by
  rw [Submodule.Quotient.eq, sub_eq_add']

lemma z2_a : ∀ a b c : ZMod 2, a + b = c ↔ b = c + a := by decide
lemma z2_b : ∀ a b c d : ZMod 2, a + c = b + d ↔ a + b = c + d := by decide
lemma z2_c : ∀ a b c d : ZMod 2, a + b + c = d ↔ a = d + b + c := by decide
lemma z2_d : ∀ a b c d : ZMod 2, a + b + c + d = 0 → a = b + c + d := by decide
lemma z2_e : ∀ a b c d e s : ZMod 2,
    (a + c = b + d + e + s ↔ a + b = c + d + e + s) := by decide

/-- `dot z ·` is constant on cosets of `orth K` when `z ∈ K`. -/
lemma dot_const_right {n : ℕ} (K : Submodule (ZMod 2) (V n)) (z y y' : V n) (hz : z ∈ K)
    (hy : (Submodule.Quotient.mk y : V n ⧸ orth K) = Submodule.Quotient.mk y') :
    dot z y = dot z y' := by
  have h0 : dot z (y + y') = 0 := ((mk_eq_iff_add_mem _ _ _).mp hy) z hz
  rw [dot_add_right] at h0
  have := (z2_a (dot z y) (dot z y') 0).mp h0
  rw [this, zero_add]

/-- `dot · w` is constant on cosets of `K` when `w ∈ orth K`. -/
lemma dot_const_left {n : ℕ} (K : Submodule (ZMod 2) (V n)) (x x' w : V n) (hw : w ∈ orth K)
    (hx : (Submodule.Quotient.mk x : V n ⧸ K) = Submodule.Quotient.mk x') :
    dot x w = dot x' w := by
  have h0 : dot (x + x') w = 0 := hw _ ((mk_eq_iff_add_mem _ _ _).mp hx)
  rw [dot_add_left] at h0
  have := (z2_a (dot x w) (dot x' w) 0).mp h0
  rw [this, zero_add]

section spec
variable {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
  (π : (V n ⧸ K) ≃ (V n ⧸ orth K))

def uF (τ : Transcript Q) (x : V n) : ZMod 2 :=
  (tval τ x).1 + dot x (rep (orth K) (π (Submodule.Quotient.mk x)))

def vG (τ : Transcript Q) (y : V n) : ZMod 2 :=
  (tval τ y).2 + dot (rep K (π.symm (Submodule.Quotient.mk y))) y

def ConsF (τ : Transcript Q) : Prop :=
  ∀ x ∈ Q, ∀ x' ∈ Q, (Submodule.Quotient.mk x : V n ⧸ K) = Submodule.Quotient.mk x' →
    uF Q K π τ x = uF Q K π τ x'

def ConsG (τ : Transcript Q) : Prop :=
  ∀ y ∈ Q, ∀ y' ∈ Q, (Submodule.Quotient.mk y : V n ⧸ orth K) = Submodule.Quotient.mk y' →
    vG Q K π τ y = vG Q K π τ y'

def SF (τ : Transcript Q) : Finset ((V n ⧸ K) × ZMod 2) :=
  Q.image (fun x => ((Submodule.Quotient.mk x : V n ⧸ K), uF Q K π τ x))

def SG (τ : Transcript Q) : Finset ((V n ⧸ orth K) × ZMod 2) :=
  Q.image (fun y => ((Submodule.Quotient.mk y : V n ⧸ orth K), vG Q K π τ y))

lemma tval_of_mem {τ : Transcript Q} {x : V n} (hx : x ∈ Q) : tval τ x = τ ⟨x, hx⟩ := by
  unfold tval; rw [dif_pos hx]

lemma transcript_eq_iff (f g : V n → ZMod 2) (τ : Transcript Q) :
    transcript Q f g = τ ↔ ∀ x ∈ Q, f x = (tval τ x).1 ∧ g x = (tval τ x).2 := by
  constructor
  · rintro rfl x hx
    rw [tval_of_mem Q hx]; exact ⟨rfl, rfl⟩
  · intro H
    funext x
    obtain ⟨h1, h2⟩ := H x.1 x.2
    rw [tval_of_mem Q x.2] at h1 h2
    exact Prod.ext h1 h2

lemma fFun_eq_iff (τ : Transcript Q) (h : V n ⧸ K → ZMod 2) (x : V n) :
    fFun K π h x = (tval τ x).1 ↔ h (Submodule.Quotient.mk x) = uF Q K π τ x := by
  unfold fFun uF; exact z2_a _ _ _

lemma gFun_eq_iff (τ : Transcript Q) (hb : V n ⧸ orth K → ZMod 2) (y : V n) :
    gFun K π hb y = (tval τ y).2 ↔ hb (Submodule.Quotient.mk y) = vG Q K π τ y := by
  unfold gFun vG; exact z2_a _ _ _

lemma rho_cond (τ : Transcript Q) (h : V n ⧸ K → ZMod 2) (hb : V n ⧸ orth K → ZMod 2) :
    transcript Q (fFun K π h) (gFun K π hb) = τ ↔
      (∀ p ∈ SF Q K π τ, h p.1 = p.2) ∧ (∀ p ∈ SG Q K π τ, hb p.1 = p.2) := by
  rw [transcript_eq_iff]
  simp only [SF, SG, Finset.forall_mem_image, fFun_eq_iff Q K π τ, gFun_eq_iff Q K π τ]
  constructor
  · intro H; exact ⟨fun x hx => (H x hx).1, fun x hx => (H x hx).2⟩
  · intro H x hx; exact ⟨H.1 hx, H.2 hx⟩

lemma pinCons_SF (τ : Transcript Q) : PinCons (SF Q K π τ) ↔ ConsF Q K π τ := by
  simp only [PinCons, SF, Finset.forall_mem_image, ConsF]

lemma pinCons_SG (τ : Transcript Q) : PinCons (SG Q K π τ) ↔ ConsG Q K π τ := by
  simp only [PinCons, SG, Finset.forall_mem_image, ConsG]

lemma image_SF (τ : Transcript Q) : (SF Q K π τ).image Prod.fst = Fset Q K := by
  simp only [SF, Fset, Finset.image_image]; rfl

lemma image_SG (τ : Transcript Q) : (SG Q K π τ).image Prod.fst = Gset Q K := by
  simp only [SG, Gset, Finset.image_image]; rfl

lemma rhoKP_eq (τ : Transcript Q) :
    rhoKP Q K π τ = if ConsF Q K π τ ∧ ConsG Q K π τ then
      (2 : ℝ) ^ (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ)) else 0 := by
  unfold rhoKP
  have hf : (fun hh : (V n ⧸ K → ZMod 2) × (V n ⧸ orth K → ZMod 2) =>
      transcript Q (fFun K π hh.1) (gFun K π hh.2) = τ) =
      (fun hh => (∀ p ∈ SF Q K π τ, hh.1 p.1 = p.2) ∧ (∀ p ∈ SG Q K π τ, hh.2 p.1 = p.2)) := by
    funext hh; exact propext (rho_cond Q K π τ hh.1 hh.2)
  rw [hf, uprob_prod (fun h : V n ⧸ K → ZMod 2 => ∀ p ∈ SF Q K π τ, h p.1 = p.2)
    (fun hb : V n ⧸ orth K → ZMod 2 => ∀ p ∈ SG Q K π τ, hb p.1 = p.2),
    uprob_pins, uprob_pins, image_SF, image_SG]
  simp only [pinCons_SF, pinCons_SG]
  by_cases h1 : ConsF Q K π τ <;> by_cases h2 : ConsG Q K π τ <;> simp only [h1, h2, if_true,
    if_false, and_true, and_false, mul_zero, zero_mul]
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; push_cast; ring


lemma z2_f : ∀ a b c : ZMod 2, a + (b + c) + b = a + c := by decide
lemma z2_g : ∀ a b c d : ZMod 2, a + b = c + d → a = c + (b + d) := by decide
lemma z2_h : ∀ a b c d : ZMod 2, a + b = c + d → a = c + (d + b) := by decide

lemma uF_eq_iff (τ : Transcript Q) {x x' : V n}
    (h : (Submodule.Quotient.mk x : V n ⧸ K) = Submodule.Quotient.mk x') :
    uF Q K π τ x = uF Q K π τ x' ↔
      (tval τ x).1 + (tval τ x').1 = dot (x + x') (rep (orth K) (π (Submodule.Quotient.mk x))) := by
  unfold uF; rw [← h, dot_add_left]; exact z2_b _ _ _ _

lemma vG_eq_iff (τ : Transcript Q) {y y' : V n}
    (h : (Submodule.Quotient.mk y : V n ⧸ orth K) = Submodule.Quotient.mk y') :
    vG Q K π τ y = vG Q K π τ y' ↔
      (tval τ y).2 + (tval τ y').2 = dot (rep K (π.symm (Submodule.Quotient.mk y))) (y + y') := by
  unfold vG; rw [← h, dot_add_right]; exact z2_b _ _ _ _

lemma compat_iff (τ : Transcript Q) :
    Compat Q K π τ ↔ ConsF Q K π τ ∧ ConsG Q K π τ := by
  constructor
  · intro hC
    refine ⟨fun x hx x' hx' h => ?_, fun y hy y' hy' h => ?_⟩
    · rw [uF_eq_iff Q K π τ h]
      exact (hC (Submodule.Quotient.mk x)).1 x hx x' hx' rfl h.symm _ (rep_mk _ _)
    · rw [vG_eq_iff Q K π τ h]
      have hD : π (π.symm (Submodule.Quotient.mk y)) = Submodule.Quotient.mk y :=
        Equiv.apply_symm_apply _ _
      exact (hC (π.symm (Submodule.Quotient.mk y))).2 y hy y' hy' hD.symm (h.symm.trans hD.symm) _
        (rep_mk _ _)
  · rintro ⟨hF, hG⟩ C
    constructor
    · intro x hx x' hx' hxC hx'C y hy
      have h := hxC.trans hx'C.symm
      rw [(uF_eq_iff Q K π τ h).mp (hF x hx x' hx' h)]
      apply dot_const_right K _ _ _ ((mk_eq_iff_add_mem _ _ _).mp h)
      rw [rep_mk, hxC, hy]
    · intro y hy y' hy' hyD hy'D x hxC
      have h := hyD.trans hy'D.symm
      rw [(vG_eq_iff Q K π τ h).mp (hG y hy y' hy' h)]
      apply dot_const_left K _ _ _ ((mk_eq_iff_add_mem _ _ _).mp h)
      rw [rep_mk, hxC, hyD, Equiv.symm_apply_apply]

def Hgraph (C : V n ⧸ K) (D : V n ⧸ orth K) : Prop :=
  (∀ x ∈ Q, ∀ x' ∈ Q, (Submodule.Quotient.mk x : V n ⧸ K) = C →
      (Submodule.Quotient.mk x' : V n ⧸ K) = C →
      ∀ y : V n, (Submodule.Quotient.mk y : V n ⧸ orth K) = D →
        dot (x + x') (rep (orth K) (π C)) = dot (x + x') y) ∧
  (∀ y ∈ Q, ∀ y' ∈ Q, (Submodule.Quotient.mk y : V n ⧸ orth K) = D →
      (Submodule.Quotient.mk y' : V n ⧸ orth K) = D →
      ∀ x : V n, (Submodule.Quotient.mk x : V n ⧸ K) = C →
        dot (rep K (π.symm D)) (y + y') = dot x (y + y'))

lemma pinGraph_eq_H (τ : Transcript Q) (hF : ConsF Q K π τ) (hG : ConsG Q K π τ) :
    pinGraph Q K τ = Hgraph Q K π := by
  funext C D
  apply propext
  have e1 : ∀ x ∈ Q, ∀ x' ∈ Q, (Submodule.Quotient.mk x : V n ⧸ K) = C →
      (Submodule.Quotient.mk x' : V n ⧸ K) = C →
      (tval τ x).1 + (tval τ x').1 = dot (x + x') (rep (orth K) (π C)) := by
    intro x hx x' hx' h1 h2
    have := (uF_eq_iff Q K π τ (h1.trans h2.symm)).mp (hF x hx x' hx' (h1.trans h2.symm))
    rw [h1] at this; exact this
  have e2 : ∀ y ∈ Q, ∀ y' ∈ Q, (Submodule.Quotient.mk y : V n ⧸ orth K) = D →
      (Submodule.Quotient.mk y' : V n ⧸ orth K) = D →
      (tval τ y).2 + (tval τ y').2 = dot (rep K (π.symm D)) (y + y') := by
    intro y hy y' hy' h1 h2
    have := (vG_eq_iff Q K π τ (h1.trans h2.symm)).mp (hG y hy y' hy' (h1.trans h2.symm))
    rw [h1] at this; exact this
  unfold pinGraph Hgraph
  constructor
  · rintro ⟨A, B⟩
    refine ⟨fun x hx x' hx' h1 h2 y hy => ?_, fun y hy y' hy' h1 h2 x hx => ?_⟩
    · rw [← e1 x hx x' hx' h1 h2]; exact A x hx x' hx' h1 h2 y hy
    · rw [← e2 y hy y' hy' h1 h2]; exact B y hy y' hy' h1 h2 x hx
  · rintro ⟨A, B⟩
    refine ⟨fun x hx x' hx' h1 h2 y hy => ?_, fun y hy y' hy' h1 h2 x hx => ?_⟩
    · rw [e1 x hx x' hx' h1 h2]; exact A x hx x' hx' h1 h2 y hy
    · rw [e2 y hy y' hy' h1 h2]; exact B y hy y' hy' h1 h2 x hx

def aF (a1 : Fset Q K → ZMod 2) (C : V n ⧸ K) : ZMod 2 :=
  if h : C ∈ Fset Q K then a1 ⟨C, h⟩ else 0

def aG (a2 : Gset Q K → ZMod 2) (D : V n ⧸ orth K) : ZMod 2 :=
  if h : D ∈ Gset Q K then a2 ⟨D, h⟩ else 0

def τA (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)) : Transcript Q := fun x =>
  (aF Q K a.1 (Submodule.Quotient.mk x.1) +
      dot (x.1 + anchor Q K (Submodule.Quotient.mk x.1))
        (rep (orth K) (π (Submodule.Quotient.mk x.1))),
    aG Q K a.2 (Submodule.Quotient.mk x.1) +
      dot (rep K (π.symm (Submodule.Quotient.mk x.1)))
        (x.1 + anchor Q (orth K) (Submodule.Quotient.mk x.1)))

lemma memF {x : V n} (hx : x ∈ Q) : (Submodule.Quotient.mk x : V n ⧸ K) ∈ Fset Q K :=
  Finset.mem_image_of_mem _ hx

lemma memG {x : V n} (hx : x ∈ Q) : (Submodule.Quotient.mk x : V n ⧸ orth K) ∈ Gset Q K :=
  Finset.mem_image_of_mem _ hx

lemma uF_τA (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)) {x : V n} (hx : x ∈ Q) :
    uF Q K π (τA Q K π a) x = aF Q K a.1 (Submodule.Quotient.mk x) +
      dot (anchor Q K (Submodule.Quotient.mk x)) (rep (orth K) (π (Submodule.Quotient.mk x))) := by
  unfold uF; rw [tval_of_mem Q hx]; simp only [τA]; rw [dot_add_left]; exact z2_f _ _ _

lemma vG_τA (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)) {y : V n} (hy : y ∈ Q) :
    vG Q K π (τA Q K π a) y = aG Q K a.2 (Submodule.Quotient.mk y) +
      dot (rep K (π.symm (Submodule.Quotient.mk y))) (anchor Q (orth K) (Submodule.Quotient.mk y)) := by
  unfold vG; rw [tval_of_mem Q hy]; simp only [τA]; rw [dot_add_right]; exact z2_f _ _ _

lemma consF_τA (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)) : ConsF Q K π (τA Q K π a) := by
  intro x hx x' hx' h; rw [uF_τA Q K π a hx, uF_τA Q K π a hx', h]

lemma consG_τA (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)) : ConsG Q K π (τA Q K π a) := by
  intro y hy y' hy' h; rw [vG_τA Q K π a hy, vG_τA Q K π a hy', h]

lemma anchorAns_τA (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2)) :
    anchorAns Q K (τA Q K π a) = a := by
  unfold anchorAns
  apply Prod.ext
  · funext C
    obtain ⟨hm, hc⟩ := anchor_spec Q K C.1 C.2
    simp only
    rw [tval_of_mem Q hm]; simp only [τA]
    rw [hc, add_self', dot_zero_left, add_zero]
    unfold aF; rw [dif_pos C.2]
  · funext D
    obtain ⟨hm, hc⟩ := anchor_spec Q (orth K) D.1 D.2
    simp only
    rw [tval_of_mem Q hm]; simp only [τA]
    rw [hc, add_self', dot_zero_right, add_zero]
    unfold aG; rw [dif_pos D.2]

lemma uniq (τ : Transcript Q) (a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2))
    (hF : ConsF Q K π τ) (hG : ConsG Q K π τ) (ha : anchorAns Q K τ = a) :
    τ = τA Q K π a := by
  subst ha
  funext ⟨x, hx⟩
  apply Prod.ext
  · obtain ⟨hm, hc⟩ := anchor_spec Q K (Submodule.Quotient.mk x) (memF Q K hx)
    have e := hF x hx _ hm hc.symm
    unfold uF at e
    rw [hc, tval_of_mem Q hx] at e
    simp only [τA]
    unfold aF anchorAns
    rw [dif_pos (memF Q K hx), dot_add_left]
    exact z2_g _ _ _ _ e
  · obtain ⟨hm, hc⟩ := anchor_spec Q (orth K) (Submodule.Quotient.mk x) (memG Q K hx)
    have e := hG x hx _ hm hc.symm
    unfold vG at e
    rw [hc, tval_of_mem Q hx] at e
    simp only [τA]
    unfold aG anchorAns
    rw [dif_pos (memG Q K hx), dot_add_right]
    exact z2_g _ _ _ _ e

lemma pos_imp (τ : Transcript Q) (h : 0 < rhoKP Q K π τ) : ConsF Q K π τ ∧ ConsG Q K π τ := by
  rw [rhoKP_eq] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd h (lt_irrefl 0)

lemma rho_eq_compat (τ : Transcript Q) : rhoKP Q K π τ =
      (2 : ℝ) ^ (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ)) *
        (if Compat Q K π τ then 1 else 0) := by
  rw [rhoKP_eq]
  by_cases hc : Compat Q K π τ
  · rw [if_pos ((compat_iff Q K π τ).mp hc), if_pos hc, mul_one]
  · rw [if_neg (fun h => hc ((compat_iff Q K π τ).mpr h)), if_neg hc, mul_zero]

end spec

end ExtremalForrelation.Nonadaptive.Lemma7Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma7Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (π : (V n ⧸ K) ≃ (V n ⧸ orth K)) :
    (∃ H : V n ⧸ K → V n ⧸ orth K → Prop,
      ∀ τ : Transcript Q, 0 < rhoKP Q K π τ → pinGraph Q K τ = H) ∧
    (∀ a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2),
      ∑ τ ∈ Finset.univ.filter (fun τ : Transcript Q => anchorAns Q K τ = a), rhoKP Q K π τ =
        (2 : ℝ) ^ (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ))) ∧
    (∀ a : (Fset Q K → ZMod 2) × (Gset Q K → ZMod 2),
      ∃! τ : Transcript Q, 0 < rhoKP Q K π τ ∧ anchorAns Q K τ = a) ∧
    (∀ τ : Transcript Q, rhoKP Q K π τ =
      (2 : ℝ) ^ (-(((Fset Q K).card + (Gset Q K).card : ℕ) : ℤ)) *
        (if Compat Q K π τ then 1 else 0)) := by
  refine ⟨⟨Hgraph Q K π, fun τ hτ => ?_⟩, fun a => ?_, fun a => ?_,
    fun τ => rho_eq_compat Q K π τ⟩
  · obtain ⟨hF, hG⟩ := pos_imp Q K π τ hτ
    exact pinGraph_eq_H Q K π τ hF hG
  · rw [Finset.sum_eq_single_of_mem (τA Q K π a) (by simp [anchorAns_τA])]
    · rw [rhoKP_eq, if_pos ⟨consF_τA Q K π a, consG_τA Q K π a⟩]
    · intro τ hτ hne
      rw [rhoKP_eq, if_neg]
      rintro ⟨hF, hG⟩
      exact hne (uniq Q K π τ a hF hG (Finset.mem_filter.mp hτ).2)
  · refine ⟨τA Q K π a, ⟨?_, anchorAns_τA Q K π a⟩, fun τ hτ => ?_⟩
    · rw [rhoKP_eq, if_pos ⟨consF_τA Q K π a, consG_τA Q K π a⟩]
      exact zpow_pos (by norm_num) _
    · obtain ⟨hF, hG⟩ := pos_imp Q K π τ hτ.1
      exact uniq Q K π τ a hF hG hτ.2
