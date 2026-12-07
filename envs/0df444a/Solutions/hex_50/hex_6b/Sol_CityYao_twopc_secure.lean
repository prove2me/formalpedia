-- Prove2me | solution 1 for CityYao.twopc_secure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:25:48.0834+00:00
-- url     : https://prove2.me/submissions/fb47a495-b367-4521-9fd8-89fccbbc2eee

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

variable {n G m κ : ℕ}

lemma lx_cancel (a b : Lab κ) : lx a (lx a b) = b := by
  unfold lx; ext <;> simp

lemma lx_cancel' (a b c : Lab κ) : lx (lx a b) (lx (lx a b) c) = c := lx_cancel _ _

lemma lx_comm (a b : Lab κ) : lx a b = lx b a := by
  unfold lx; ext <;> simp [Bool.xor_comm]

lemma lx_assoc (a b c : Lab κ) : lx (lx a b) c = lx a (lx b c) := by
  unfold lx; ext <;> simp [Bool.xor_assoc]

lemma gOf_lt (w : Fin (n + G)) (h : ¬ w.val < n) (C : Circuit n G m) (hC : C.WF) :
    (C.ia (gOf w h)).val < w.val ∧ (C.ib (gOf w h)).val < w.val := by
  have := hC (gOf w h)
  have e : (gOf w h).val = w.val - n := rfl
  omega

lemma gw_gOf (w : Fin (n + G)) (h : ¬ w.val < n) : gw (gOf w h) = w := by
  ext; simp [gw, gOf]; omega

lemma wv_input (C : Circuit n G m) (x : Fin n → Bool) (w : Fin (n + G)) (h : w.val < n) :
    wv C x w = x ⟨w.val, h⟩ := by
  rw [wv]; simp [h]

lemma wv_gate (C : Circuit n G m) (hC : C.WF) (x : Fin n → Bool) (w : Fin (n + G))
    (h : ¬ w.val < n) :
    wv C x w = C.op (gOf w h) (wv C x (C.ia (gOf w h))) (wv C x (C.ib (gOf w h))) := by
  obtain ⟨h1, h2⟩ := gOf_lt w h C hC
  rw [wv]; simp [h, h1, h2]

lemma ev_input (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (gc : GC n G m κ)
    (w : Fin (n + G)) (h : w.val < n) : ev F C gc w = gc.X ⟨w.val, h⟩ := by
  rw [ev]; simp [h]

lemma ev_gate (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF) (gc : GC n G m κ)
    (w : Fin (n + G)) (h : ¬ w.val < n) :
    ev F C gc w =
      lx (lx (F (ev F C gc (C.ia (gOf w h))).1
                (gOf w h, (ev F C gc (C.ia (gOf w h))).2, (ev F C gc (C.ib (gOf w h))).2, false))
             (F (ev F C gc (C.ib (gOf w h))).1
                (gOf w h, (ev F C gc (C.ia (gOf w h))).2, (ev F C gc (C.ib (gOf w h))).2, true)))
        (gc.tab (gOf w h) (ev F C gc (C.ia (gOf w h))).2 (ev F C gc (C.ib (gOf w h))).2) := by
  obtain ⟨h1, h2⟩ := gOf_lt w h C hC
  rw [ev]; simp [h, h1, h2]

lemma inw_val (j : Fin n) : (inw (G := G) j).val = j.val := rfl

/-- Every wire carries the label of its value. -/
lemma ev_garble (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF)
    (x : Fin n → Bool) (c : Coins n G κ) :
    ∀ w, ev F C (garble F C x c) w = lab c.1 c.2 w (wv C x w) := by
  suffices H : ∀ k, ∀ w : Fin (n + G), w.val = k →
      ev F C (garble F C x c) w = lab c.1 c.2 w (wv C x w) from fun w => H _ w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw
    by_cases h : w.val < n
    · rw [ev_input F C _ w h, wv_input C x w h]
      simp only [garble]
      rfl
    · obtain ⟨h1, h2⟩ := gOf_lt w h C hC
      rw [ev_gate F C hC _ w h, wv_gate C hC x w h,
        ih _ (hw ▸ h1) _ rfl, ih _ (hw ▸ h2) _ rfl]
      simp only [garble, row, rowWith, lab]
      have e1 : ∀ a b : Bool, xor (xor a b) a = b := by decide
      simp only [e1, gw_gOf]
      exact lx_cancel _ _

theorem yao_correct' (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (c : Coins n G κ) :
    decode C (garble F C x c) (ev F C (garble F C x c)) = eval C x := by
  funext j
  simp only [decode]
  rw [ev_garble F C hC x c]
  simp only [lab, eval, garble]
  cases c.2 (C.out j) <;> cases wv C x (C.out j) <;> rfl

end CityYao

namespace CityYao

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

lemma prob_dummy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop) :
    prob (fun p : X × Y => E p.1) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have : (univ.filter (fun p : X × Y => E p.1)) = (univ.filter E) ×ˢ (univ : Finset Y) := by
    ext p; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

/-- If `E` factors through the first component of an equivalence to a product with a nonempty
second factor, the probabilities agree. -/
lemma prob_map {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : Ω ≃ X × Y) (E : Ω → Prop) (E' : X → Prop) (h : ∀ w, E w ↔ E' (e w).1) :
    prob E = prob E' := by
  rw [prob_congr E (fun w => E' (e w).1) h,
    prob_equiv e (fun q : X × Y => E' q.1), prob_dummy]

end CityYao

namespace CityYao

variable {n G m κ : ℕ}

lemma lab0_input (C : Circuit n G m) (c : CoinsFX n G κ) (w : Fin (n + G)) (h : w.val < n) :
    lab0 C c w = (c.1 w, c.2.1 w) := by
  rw [lab0]; simp [h]

lemma lab0_gate (C : Circuit n G m) (hC : C.WF) (c : CoinsFX n G κ) (w : Fin (n + G))
    (h : ¬ w.val < n) :
    lab0 C c w = if C.op (gOf w h) = xor then
      lx (lab0 C c (C.ia (gOf w h))) (lab0 C c (C.ib (gOf w h))) else (c.1 w, c.2.1 w) := by
  obtain ⟨h1, h2⟩ := gOf_lt w h C hC
  rw [lab0]; simp [h, h1, h2]

lemma evFX_input (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (gc : GC n G m κ)
    (w : Fin (n + G)) (h : w.val < n) : evFX F C gc w = gc.X ⟨w.val, h⟩ := by
  rw [evFX]; simp [h]

lemma evFX_gate (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF)
    (gc : GC n G m κ) (w : Fin (n + G)) (h : ¬ w.val < n) :
    evFX F C gc w =
      if C.op (gOf w h) = xor then
        lx (evFX F C gc (C.ia (gOf w h))) (evFX F C gc (C.ib (gOf w h)))
      else
      lx (lx (F (evFX F C gc (C.ia (gOf w h))).1
                (gOf w h, (evFX F C gc (C.ia (gOf w h))).2, (evFX F C gc (C.ib (gOf w h))).2,
                  false))
             (F (evFX F C gc (C.ib (gOf w h))).1
                (gOf w h, (evFX F C gc (C.ia (gOf w h))).2, (evFX F C gc (C.ib (gOf w h))).2,
                  true)))
        (gc.tab (gOf w h) (evFX F C gc (C.ia (gOf w h))).2 (evFX F C gc (C.ib (gOf w h))).2) := by
  obtain ⟨h1, h2⟩ := gOf_lt w h C hC
  rw [evFX]; simp [h, h1, h2]

lemma labFX_col (C : Circuit n G m) (c : CoinsFX n G κ) (w : Fin (n + G)) (b : Bool) :
    (labFX C c w b).2 = xor (lab0 C c w).2 b := by
  cases b <;> simp [labFX, lx]

lemma ev_garbleFX (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF)
    (x : Fin n → Bool) (c : CoinsFX n G κ) :
    ∀ w, evFX F C (garbleFX F C x c) w = labFX C c w (wv C x w) := by
  suffices H : ∀ k, ∀ w : Fin (n + G), w.val = k →
      evFX F C (garbleFX F C x c) w = labFX C c w (wv C x w) from fun w => H _ w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw
    by_cases h : w.val < n
    · rw [evFX_input F C _ w h, wv_input C x w h]
      rfl
    · obtain ⟨h1, h2⟩ := gOf_lt w h C hC
      rw [evFX_gate F C hC _ w h, wv_gate C hC x w h,
        ih _ (hw ▸ h1) _ rfl, ih _ (hw ▸ h2) _ rfl]
      by_cases hx : C.op (gOf w h) = xor
      · rw [if_pos hx, hx]
        simp only [labFX, lab0_gate C hC c w h, if_pos hx]
        cases wv C x (C.ia (gOf w h)) <;> cases wv C x (C.ib (gOf w h)) <;>
          simp only [Bool.xor_true, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] <;>
          apply Prod.ext <;> (try funext i) <;>
          simp [lx, Bool.xor_comm, Bool.xor_left_comm]
      · rw [if_neg hx]
        simp only [garbleFX, if_neg hx, labFX_col]
        have e1 : ∀ a b : Bool, xor (xor a b) a = b := by decide
        simp only [e1, gw_gOf]
        exact lx_cancel _ _

theorem freexor_correct' (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (c : CoinsFX n G κ) :
    decode C (garbleFX F C x c) (evFX F C (garbleFX F C x c)) = eval C x := by
  funext j
  simp only [decode]
  rw [ev_garbleFX F C hC x c, labFX_col]
  simp only [eval, garbleFX]
  cases (lab0 C c (C.out j)).2 <;> cases wv C x (C.out j) <;> rfl

end CityYao

namespace CityYao

variable {n G m κ : ℕ}

/-- split keys into active / inactive keys and permute bits into active colours. -/
def actEquiv (v : Fin (n + G) → Bool) :
    (Fin (n + G) → Bool → Key κ) × (Fin (n + G) → Bool) ≃
      (Fin (n + G) → Lab κ) × (Fin (n + G) → Key κ) where
  toFun c := (fun w => (c.1 w (v w), xor (c.2 w) (v w)), fun w => c.1 w (!v w))
  invFun s := (fun w b => if b = v w then (s.1 w).1 else s.2 w, fun w => xor (s.1 w).2 (v w))
  left_inv c := by
    rcases c with ⟨K, p⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext w b
      by_cases hb : b = v w
      · simp [hb]
      · have : b = !v w := by cases b <;> cases h : v w <;> simp_all
        simp [hb, this]
    · funext w; simp
  right_inv s := by
    rcases s with ⟨A, B⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext w; simp
    · funext w; simp

lemma hyb_last_eq (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF)
    (x : Fin n → Bool) (h : HCoins n G κ) :
    hyb F C x (n + G) h =
      sim F C (eval C x) (fun w => (h.1 w (wv C x w), xor (h.2.1 w) (wv C x w)), h.2.2) := by
  rcases h with ⟨K, p, U⟩
  simp only [hyb, hybWith, sim]
  congr 1
  · funext g ca cb
    have ha := (C.ia g).isLt
    have hb := (C.ib g).isLt
    have hw : wv C x (gw g) = C.op g (wv C x (C.ia g)) (wv C x (C.ib g)) := by
      have hn : ¬ (gw (n := n) g).val < n := by simp [gw]
      rw [wv_gate C hC x _ hn]
      have : gOf (gw g) hn = g := by ext; simp [gOf, gw]
      rw [this]
    by_cases h1 : ca = xor (p (C.ia g)) (wv C x (C.ia g)) ∧
        cb = xor (p (C.ib g)) (wv C x (C.ib g))
    · obtain ⟨e1, e2⟩ := h1
      have hc : ¬ conv C x p (n + G) g ca cb := by
        simp only [conv, e1, e2]
        cases p (C.ia g) <;> cases wv C x (C.ia g) <;> cases p (C.ib g) <;>
          cases wv C x (C.ib g) <;> simp
      simp only [hc, if_false]
      subst e1 e2
      simp only [rowWith, lab, hw]
      have e3 : ∀ a b : Bool, xor (xor a b) a = b := by decide
      simp [e3]
    · have hc : conv C x p (n + G) g ca cb := by
        simp only [conv]
        by_contra hh
        simp only [not_or, not_and, not_not] at hh
        apply h1
        constructor
        · have := hh.1 ha; rw [← this]; cases ca <;> cases p (C.ia g) <;> rfl
        · have := hh.2 hb; rw [← this]; cases cb <;> cases p (C.ib g) <;> rfl
      simp only [hc, if_true]
      symm
      rw [ite_eq_right_iff]
      intro h; exact absurd h h1
  · funext j
    have hj : (inw (G := G) j).val < n := j.isLt
    simp only [lab, wv_input C x _ hj]
    rfl
  · funext j
    simp [eval]

theorem hyb_last' (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF)
    (x : Fin n → Bool) (D : Dist (GC n G m κ)) :
    hybProb F C x D (n + G) =
      prob (fun q : D.Ω × SimCoins n G κ => D.run q.1 (sim F C (eval C x) q.2) = true) := by
  unfold hybProb
  let e : D.Ω × HCoins n G κ ≃ (D.Ω × SimCoins n G κ) × (Fin (n + G) → Key κ) :=
    { toFun := fun q => ((q.1, ((actEquiv (wv C x) (q.2.1, q.2.2.1)).1, q.2.2.2)),
          (actEquiv (wv C x) (q.2.1, q.2.2.1)).2)
      invFun := fun r => (r.1.1, ((actEquiv (wv C x)).symm (r.1.2.1, r.2)).1,
          ((actEquiv (wv C x)).symm (r.1.2.1, r.2)).2, r.1.2.2)
      left_inv := fun q => by
        rcases q with ⟨ω, K, p, U⟩
        simp only [Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun r => by
        rcases r with ⟨⟨ω, A, U⟩, B⟩
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine prob_map e _ _ (fun q => ?_)
  rcases q with ⟨ω, K, p, U⟩
  rw [hyb_last_eq F C hC x]
  rfl

end CityYao

namespace CityYao

variable {n G m κ : ℕ}

lemma lx_inj_left {a b c : Lab κ} (h : lx a c = lx b c) : a = b := by
  have h' := congrArg (fun z => lx z c) h
  have e : ∀ z : Lab κ, lx (lx z c) c = z := fun z => by
    rw [lx_comm (lx z c) c, lx_comm z c, lx_cancel]
  rwa [e, e] at h'

lemma lx_inj_right {a b c : Lab κ} (h : lx c a = lx c b) : a = b := by
  rw [lx_comm c a, lx_comm c b] at h; exact lx_inj_left h

lemma wv_gw (C : Circuit n G m) (hC : C.WF) (x : Fin n → Bool) (g : Fin G) :
    wv C x (gw g) = C.op g (wv C x (C.ia g)) (wv C x (C.ib g)) := by
  have hn : ¬ (gw (n := n) g).val < n := by simp [gw]
  rw [wv_gate C hC x _ hn]
  have : gOf (gw g) hn = g := by ext; simp [gOf, gw]
  rw [this]

lemma wv_inw (C : Circuit n G m) (x : Fin n → Bool) (j : Fin n) :
    wv C x (inw j) = x j := by
  have hj : (inw (G := G) j).val < n := j.isLt
  rw [wv_input C x _ hj]; rfl

/-! ## Real world -/

/-- keys with the inactive key of wire `i` replaced by `k`. -/
def updK (v : Fin (n + G) → Bool) (i : Fin (n + G)) (K : Fin (n + G) → Bool → Key κ)
    (k : Key κ) : Fin (n + G) → Bool → Key κ :=
  fun w b => if w = i ∧ b ≠ v i then k else K w b

lemma swapK_invol (v : Fin (n + G) → Bool) (i : Fin (n + G))
    (K : Fin (n + G) → Bool → Key κ) (k : Key κ) :
    (updK v i (updK v i K k) (K i (!v i)), updK v i K k i (!v i)) = (K, k) := by
  refine Prod.ext (funext fun w => funext fun b => ?_) ?_
  · show updK v i (updK v i K k) (K i (!v i)) w b = K w b
    unfold updK
    by_cases h : w = i ∧ b ≠ v i
    · rw [if_pos h]
      obtain ⟨rfl, hb⟩ := h
      have : b = !v w := by cases b <;> cases hh : v w <;> simp_all
      rw [this]
    · rw [if_neg h, if_neg h]
  · show updK v i K k i (!v i) = k
    unfold updK
    rw [if_pos ⟨rfl, by cases v i <;> simp⟩]

def swapK (v : Fin (n + G) → Bool) (i : Fin (n + G)) :
    (Fin (n + G) → Bool → Key κ) × Key κ ≃ (Fin (n + G) → Bool → Key κ) × Key κ where
  toFun q := (updK v i q.1 q.2, q.1 i (!v i))
  invFun q := (updK v i q.1 q.2, q.1 i (!v i))
  left_inv q := swapK_invol v i q.1 q.2
  right_inv q := swapK_invol v i q.1 q.2

lemma real_eq (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (hC : C.WF) (x : Fin n → Bool)
    (i : Fin (n + G)) (K : Fin (n + G) → Bool → Key κ) (p : Fin (n + G) → Bool)
    (U : Fin G → Bool → Bool → Lab κ) (k : Key κ) :
    hybWith (redPad F C x K i (F k)) C x i.val (K, p, U) =
      hyb F C x i.val (updK (wv C x) i K k, p, U) := by
  have hpad : redPad F C x K i (F k) = fun w b => F (updK (wv C x) i K k w b) := by
    funext w b
    simp only [redPad, updK]
    split_ifs <;> rfl
  simp only [hyb, hybWith, hpad]
  congr 1
  · funext g ca cb
    by_cases hc : conv C x p i.val g ca cb
    · simp only [hc, if_true]
    · simp only [hc, if_false]
      simp only [rowWith]
      congr 1
      simp only [lab]
      refine Prod.ext ?_ rfl
      simp only [updK]
      rw [if_neg]
      rintro ⟨hgi, hne⟩
      apply hne
      have hwf := hC g
      have hgv : (gw (n := n) g).val = n + g.val := rfl
      have ha : (C.ia g).val < i.val := by rw [← hgi, hgv]; exact hwf.1
      have hb : (C.ib g).val < i.val := by rw [← hgi, hgv]; exact hwf.2
      simp only [conv, not_or, not_and, not_not] at hc
      rw [← hgi, wv_gw C hC x g, hc.1 ha, hc.2 hb]
  · funext j
    simp only [lab]
    refine Prod.ext ?_ rfl
    simp only [updK]
    rw [if_neg]
    rintro ⟨hgi, hne⟩
    apply hne
    rw [← hgi, wv_inw]

/-! ## Ideal world -/

/-- row converted at stage `i + 1` but not at stage `i`. -/
def newly (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool)
    (i : Fin (n + G)) (g : Fin G) (ca cb : Bool) : Prop :=
  conv C x p (i.val + 1) g ca cb ∧ ¬ conv C x p i.val g ca cb

/-- the first input of the row carries the inactive key of wire `i`. -/
def desA (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool)
    (i : Fin (n + G)) (g : Fin G) (ca : Bool) : Prop :=
  C.ia g = i ∧ xor ca (p (C.ia g)) ≠ wv C x i

instance (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool)
    (i : Fin (n + G)) (g : Fin G) (ca cb : Bool) : Decidable (newly C x p i g ca cb) := by
  unfold newly; infer_instance

instance (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool)
    (i : Fin (n + G)) (g : Fin G) (ca : Bool) : Decidable (desA C x p i g ca) := by
  unfold desA; infer_instance

/-- the designated side of a row: `false` if the first input carries the inactive key of `i`. -/
def des (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool)
    (i : Fin (n + G)) (g : Fin G) (ca : Bool) : Bool :=
  if desA C x p i g ca then false else true

def Phi (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool) (i : Fin (n + G))
    (q : HCoins n G κ × (Tw G → Lab κ)) : HCoins n G κ × (Tw G → Lab κ) :=
  ((q.1.1, q.1.2.1, fun g ca cb =>
      if newly C x q.1.2.1 i g ca cb then rowWith (redPad F C x q.1.1 i q.2) C q.1.1 q.1.2.1 g ca cb
      else q.1.2.2 g ca cb),
   fun t => if newly C x q.1.2.1 i t.1 t.2.1 t.2.2.1 ∧ t.2.2.2 = des C x q.1.2.1 i t.1 t.2.1
     then q.1.2.2 t.1 t.2.1 t.2.2.1 else q.2 t)

lemma newly_side (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool)
    (i : Fin (n + G)) (g : Fin G) (ca cb : Bool) (hn : newly C x p i g ca cb)
    (hd : ¬ desA C x p i g ca) : C.ib g = i ∧ xor cb (p (C.ib g)) ≠ wv C x i := by
  obtain ⟨h1, h2⟩ := hn
  simp only [conv, not_or, not_and] at h1 h2
  unfold desA at hd
  rcases h1 with ⟨ha, hva⟩ | ⟨hb, hvb⟩
  · exfalso
    have : (C.ia g).val = i.val := by
      by_contra hne
      exact h2.1 (by omega) hva
    have hi : C.ia g = i := Fin.ext this
    exact hd ⟨hi, by rw [← hi]; exact hva⟩
  · have : (C.ib g).val = i.val := by
      by_contra hne
      exact h2.2 (by omega) hvb
    have hi : C.ib g = i := Fin.ext this
    exact ⟨hi, by rw [← hi]; exact hvb⟩

lemma Phi_inj (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (i : Fin (n + G)) : Function.Injective (Phi F C x i) := by
  rintro ⟨⟨K, p, U⟩, f⟩ ⟨⟨K', p', U'⟩, f'⟩ heq
  simp only [Phi, Prod.mk.injEq] at heq
  obtain ⟨⟨rfl, rfl, hU⟩, hf⟩ := heq
  have hU' : U = U' := by
    funext g ca cb
    by_cases hn : newly C x p i g ca cb
    · have := congrFun hf (g, ca, cb, des C x p i g ca)
      simp only [hn, and_self, if_true] at this
      exact this
    · have := congrFun (congrFun (congrFun hU g) ca) cb
      simp only [hn, if_false] at this
      exact this
  subst hU'
  have hf' : f = f' := by
    funext t
    rcases t with ⟨g, ca, cb, s⟩
    by_cases hd : newly C x p i g ca cb ∧ s = des C x p i g ca
    · obtain ⟨hn, hs⟩ := hd
      have hrow := congrFun (congrFun (congrFun hU g) ca) cb
      simp only [hn, if_true] at hrow
      -- the non-designated slot agrees
      have hoth : ∀ s', s' ≠ des C x p i g ca → f (g, ca, cb, s') = f' (g, ca, cb, s') := by
        intro s' hs'
        have := congrFun hf (g, ca, cb, s')
        simp only [hs', and_false, if_false] at this
        exact this
      simp only [rowWith] at hrow
      have hrow' := lx_inj_left hrow
      by_cases hA : desA C x p i g ca
      · have hdes : des C x p i g ca = false := by simp [des, hA]
        rw [hdes] at hs hoth
        subst hs
        have hpa : ∀ ff, redPad F C x K i ff (C.ia g) (xor ca (p (C.ia g))) = ff := by
          intro ff; unfold desA at hA; simp only [redPad]; rw [if_pos ⟨hA.1, hA.2⟩]
        rw [hpa, hpa] at hrow'
        have hpb : redPad F C x K i f (C.ib g) (xor cb (p (C.ib g))) (g, ca, cb, true) =
            redPad F C x K i f' (C.ib g) (xor cb (p (C.ib g))) (g, ca, cb, true) := by
          simp only [redPad]
          split_ifs
          · exact hoth true (by simp)
          · rfl
        rw [hpb] at hrow'
        exact lx_inj_left hrow'
      · have hdes : des C x p i g ca = true := by simp [des, hA]
        rw [hdes] at hs hoth
        subst hs
        have hB := newly_side C x p i g ca cb hn hA
        have hpb : ∀ ff, redPad F C x K i ff (C.ib g) (xor cb (p (C.ib g))) = ff := by
          intro ff; simp only [redPad]; rw [if_pos ⟨hB.1, hB.2⟩]
        rw [hpb, hpb] at hrow'
        have hpa : ∀ ff, redPad F C x K i ff (C.ia g) (xor ca (p (C.ia g))) =
            F (K (C.ia g) (xor ca (p (C.ia g)))) := by
          intro ff; unfold desA at hA; simp only [redPad]; rw [if_neg hA]
        rw [hpa, hpa] at hrow'
        exact lx_inj_right hrow'
    · have := congrFun hf (g, ca, cb, s)
      simp only [hd, if_false] at this
      exact this
  subst hf'
  rfl

lemma ideal_eq (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (i : Fin (n + G)) (h : HCoins n G κ) (f : Tw G → Lab κ) :
    hybWith (redPad F C x h.1 i f) C x i.val h = hyb F C x (i.val + 1) (Phi F C x i (h, f)).1 := by
  rcases h with ⟨K, p, U⟩
  simp only [hyb, hybWith, Phi]
  congr 1
  funext g ca cb
  by_cases hc : conv C x p i.val g ca cb
  · have hc1 : conv C x p (i.val + 1) g ca cb := by
      simp only [conv] at hc ⊢
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
    have hn : ¬ newly C x p i g ca cb := fun h => h.2 hc
    simp only [hc, hc1, hn, if_true, if_false]
  · by_cases hc1 : conv C x p (i.val + 1) g ca cb
    · have hn : newly C x p i g ca cb := ⟨hc1, hc⟩
      simp only [hc, hc1, hn, if_true, if_false, not_false_eq_true, and_self]
    · have hn : ¬ newly C x p i g ca cb := fun h => hc1 h.1
      simp only [hc, hc1, hn, if_false]
      simp only [rowWith]
      simp only [conv, not_or, not_and] at hc1
      have hpa : redPad F C x K i f (C.ia g) (xor ca (p (C.ia g))) =
          F (K (C.ia g) (xor ca (p (C.ia g)))) := by
        simp only [redPad]; rw [if_neg]
        rintro ⟨hi, hne⟩
        apply hc1.1 (by rw [hi]; omega)
        rw [← hi] at hne; exact hne
      have hpb : redPad F C x K i f (C.ib g) (xor cb (p (C.ib g))) =
          F (K (C.ib g) (xor cb (p (C.ib g)))) := by
        simp only [redPad]; rw [if_neg]
        rintro ⟨hi, hne⟩
        apply hc1.2 (by rw [hi]; omega)
        rw [← hi] at hne; exact hne
      rw [hpa, hpb]

instance instFintypeTab : Fintype (Tw G → Lab κ) := inferInstance

theorem hyb_step' (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (D : Dist (GC n G m κ)) (i : Fin (n + G)) :
    |hybProb F C x D i.val - hybProb F C x D (i.val + 1)| ≤ advPRF F (privRed F C x D i) := by
  apply le_of_eq
  unfold advPRF
  congr 1
  congr 1
  · -- real world
    unfold hybProb
    symm
    let e : (D.Ω × HCoins n G κ) × Key κ ≃ (D.Ω × HCoins n G κ) × Key κ :=
      { toFun := fun q => ((q.1.1, (swapK (wv C x) i (q.1.2.1, q.2)).1, q.1.2.2),
            (swapK (wv C x) i (q.1.2.1, q.2)).2)
        invFun := fun q => ((q.1.1, ((swapK (wv C x) i).symm (q.1.2.1, q.2)).1, q.1.2.2),
            ((swapK (wv C x) i).symm (q.1.2.1, q.2)).2)
        left_inv := fun q => by
          rcases q with ⟨⟨ω, K, pU⟩, k⟩
          simp only [Prod.mk.eta, Equiv.symm_apply_apply]
        right_inv := fun q => by
          rcases q with ⟨⟨ω, K, pU⟩, k⟩
          simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
    refine prob_map e _ _ (fun q => ?_)
    rcases q with ⟨⟨ω, K, p, U⟩, k⟩
    simp only [privRed]
    rw [real_eq F C hC x i K p U k]
    rfl
  · -- ideal world
    unfold hybProb
    symm
    have hbij : Function.Bijective (Phi F C x i) :=
      Finite.injective_iff_bijective.mp (Phi_inj F C x i)
    let P := Equiv.ofBijective _ hbij
    let e : D.Ω × HCoins n G κ × (Tw G → Lab κ) ≃
        (D.Ω × HCoins n G κ) × (Tw G → Lab κ) :=
      (Equiv.prodCongr (Equiv.refl D.Ω) P).trans (Equiv.prodAssoc _ _ _).symm
    let e' : (D.Ω × HCoins n G κ) × (Tw G → Lab κ) ≃
        (D.Ω × HCoins n G κ) × (Tw G → Lab κ) :=
      (Equiv.prodAssoc _ _ _).trans e
    refine prob_map e' _ _ (fun q => ?_)
    rcases q with ⟨⟨ω, h⟩, f⟩
    simp only [privRed]
    rw [ideal_eq F C x i h f]
    rfl

end CityYao

namespace CityYao

variable {n G m κ : ℕ}

lemma hyb_zero (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (h : HCoins n G κ) : hyb F C x 0 h = garble F C x (h.1, h.2.1) := by
  rcases h with ⟨K, p, U⟩
  simp only [hyb, hybWith, garble, conv, Nat.not_lt_zero, false_and, or_self, if_false]
  rfl

lemma real_hyb0 (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (D : Dist (GC n G m κ)) :
    prob (fun q : D.Ω × Coins n G κ => D.run q.1 (garble F C x q.2) = true) =
      hybProb F C x D 0 := by
  unfold hybProb
  symm
  let e : D.Ω × HCoins n G κ ≃ (D.Ω × Coins n G κ) × (Fin G → Bool → Bool → Lab κ) :=
    { toFun := fun q => ((q.1, (q.2.1, q.2.2.1)), q.2.2.2)
      invFun := fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)
      left_inv := fun q => rfl
      right_inv := fun r => rfl }
  refine prob_map e _ _ (fun q => ?_)
  rw [hyb_zero]
  rfl

theorem yao_private' (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (D : Dist (GC n G m κ)) :
    advPriv F C x D ≤ ∑ i : Fin (n + G), advPRF F (privRed F C x D i) := by
  unfold advPriv
  rw [real_hyb0, ← hyb_last' F C hC x D]
  have htel : hybProb F C x D 0 - hybProb F C x D (n + G) =
      ∑ i : Fin (n + G), (hybProb F C x D i.val - hybProb F C x D (i.val + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => hybProb F C x D i - hybProb F C x D (i + 1)),
      Finset.sum_range_sub']
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum (fun i _ => hyb_step' F C hC x D i)

variable {n₁ n₂ : ℕ}

lemma gc₂_eq (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₁ : Fin n₁ → Bool)
    (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) :
    gc₂ F C x₁ x₂ c = garble F C (Fin.append x₁ x₂) c := by
  simp only [gc₂, garble, GC.mk.injEq, true_and, and_true]
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [msgX₁]
  · simp only [Fin.append_right, otOut, ot]
    cases x₂ j <;> rfl

theorem twopc_correct' (F : Key κ → Tw G → Lab κ)
    (C : Circuit (n₁ + n₂) G m) (hC : C.WF) (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool)
    (c : Coins (n₁ + n₂) G κ) :
    out₁ F C x₁ x₂ c = eval C (Fin.append x₁ x₂) ∧
      out₂ F C x₁ x₂ c = eval C (Fin.append x₁ x₂) := by
  have h : out₂ F C x₁ x₂ c = eval C (Fin.append x₁ x₂) := by
    simp only [out₂, gc₂_eq]
    exact yao_correct' F C hC _ c
  exact ⟨h, h⟩

theorem twopc_secure' (F : Key κ → Tw G → Lab κ)
    (C : Circuit (n₁ + n₂) G m) (hC : C.WF) (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool) :
    (∀ D : Dist (View1 n₁ n₂ G m κ),
      prob (fun q : D.Ω × Coins (n₁ + n₂) G κ => D.run q.1 (view₁ F C x₁ x₂ q.2) = true) =
        prob (fun q : D.Ω × Coins (n₁ + n₂) G κ =>
          D.run q.1 (sim₁ x₁ (eval C (Fin.append x₁ x₂)) q.2) = true)) ∧
    (∀ D : Dist (View2 n₁ n₂ G m κ),
      |prob (fun q : D.Ω × Coins (n₁ + n₂) G κ => D.run q.1 (view₂ F C x₁ x₂ q.2) = true) -
        prob (fun q : D.Ω × SimCoins (n₁ + n₂) G κ =>
          D.run q.1 (sim₂ F C x₂ (eval C (Fin.append x₁ x₂)) q.2) = true)| ≤
        ∑ i : Fin (n₁ + n₂ + G), advPRF F (privRed F C (Fin.append x₁ x₂) (viewRed x₂ D) i)) := by
  refine ⟨fun D => ?_, fun D => ?_⟩
  · refine prob_congr _ _ (fun q => ?_)
    have := (twopc_correct' F C hC x₁ x₂ q.2).2
    simp only [view₁, sim₁, this]
  · have hv : ∀ c, view₂ F C x₁ x₂ c = fmt₂ x₂ (garble F C (Fin.append x₁ x₂) c) := by
      intro c
      have := gc₂_eq F C x₁ x₂ c
      simp only [view₂, fmt₂]
      rw [← this]
      simp only [gc₂, Fin.append_left, Fin.append_right]
    have := yao_private' F C hC (Fin.append x₁ x₂) (viewRed x₂ D)
    unfold advPriv at this
    simp only [viewRed] at this
    simp only [hv, sim₂]
    exact this

end CityYao

open CityYao in
theorem solution {n₁ n₂ G m κ : ℕ} (F : Key κ → Tw G → Lab κ)
    (C : Circuit (n₁ + n₂) G m) (hC : C.WF) (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool) :
    (∀ D : CityYao.Dist (View1 n₁ n₂ G m κ),
      prob (fun q : D.Ω × Coins (n₁ + n₂) G κ => D.run q.1 (view₁ F C x₁ x₂ q.2) = true) =
        prob (fun q : D.Ω × Coins (n₁ + n₂) G κ =>
          D.run q.1 (sim₁ x₁ (eval C (Fin.append x₁ x₂)) q.2) = true)) ∧
    (∀ D : CityYao.Dist (View2 n₁ n₂ G m κ),
      |prob (fun q : D.Ω × Coins (n₁ + n₂) G κ => D.run q.1 (view₂ F C x₁ x₂ q.2) = true) -
        prob (fun q : D.Ω × SimCoins (n₁ + n₂) G κ =>
          D.run q.1 (sim₂ F C x₂ (eval C (Fin.append x₁ x₂)) q.2) = true)| ≤
        ∑ i : Fin (n₁ + n₂ + G), advPRF F (privRed F C (Fin.append x₁ x₂) (viewRed x₂ D) i)) := by
  apply CityYao.twopc_secure' <;> assumption
