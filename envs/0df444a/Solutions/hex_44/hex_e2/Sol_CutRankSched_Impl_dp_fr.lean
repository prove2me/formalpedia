-- Prove2me | solution 1 for CutRankSched.Impl.dp_fr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:15.875785+00:00
-- url     : https://prove2.me/submissions/2caa9d5d-bc9d-4e2d-946a-ec2b8d124242

import Mathlib
import Definitions.hex_5d.hex_5c.Def_ToTuring_Lib_Nat1
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_cc.hex_6e.Thm_P2M_Groundwork_PolyT_some__e6a32bd6af45
import Theorems.hex_d2.hex_e5.Thm_P2M_Groundwork_PolyT_ite__226169acf219
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_54.hex_7f.Thm_Groundwork_TM_Frag_Within_seq
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Definitions.hex_31.hex_84.Def_CutRankSched_Impl_Lib
import Definitions.hex_28.hex_91.Def_CutRankSched_Impl_PolyT
section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
theorem total_arith (E X S B c1 c3 cD Kv t1 R m t3 ld lw lc n : ℕ)
    (hE : 1 ≤ E) (hX : 1 ≤ X) (hS : 1 ≤ S) (hB : B = cD + c1 + c3 + Kv + 20000)
    (hlw : lw + 1 ≤ 9 * E) (hn : n + 2 ≤ 9 * E)
    (ht1 : t1 ≤ c1 * (lw + 1) ^ c1) (hld : ld ≤ cD * (lw + 1) ^ cD)
    (hR : R ≤ ld + 2000 * (n + 2) ^ 4 * X) (hm : m + 2 ≤ 20000 * (n + 2) ^ 5 * X * S)
    (hlc : lc ≤ R) (ht3 : t3 ≤ c3 * (lc + 1) ^ c3) :
    t1 + (m * (Kv * (R + 1) ^ Kv) + t3) ≤
      3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) * E ^ (B * (B + 2)) * X ^ (B + 2) * S := by
  have ha : 1 ≤ 9 * E := by omega
  have pa : ∀ k ≤ B, (9 * E) ^ k ≤ (9 * E) ^ B := fun k hk => Nat.pow_le_pow_right ha hk
  have hu : 1 ≤ (9 * E) ^ B := Nat.one_le_pow _ _ ha
  have huv : (9 * E) ^ B ≤ (9 * E) ^ B * X := Nat.le_mul_of_pos_right _ hX
  have hv : 1 ≤ (9 * E) ^ B * X := le_trans hu huv
  generalize hU : (9 * E) ^ B = u at *
  generalize hV : u * X = v at *
  have huv' : u ≤ v := by rw [← hV]; exact Nat.le_mul_of_pos_right _ hX
  have hG : B * u * X = cD * v + c1 * v + c3 * v + Kv * v + 20000 * v := by subst hB; rw [← hV]; ring
  generalize hGd : B * u * X = G at *
  have hB1 : 1 ≤ B := by omega
  have hG1 : 1 ≤ G := by
    have : 20000 * 1 ≤ 20000 * v := Nat.mul_le_mul_left _ hv
    omega
  have h1 : t1 ≤ G := by
    have a1 : c1 * (lw + 1) ^ c1 ≤ c1 * u := by
      exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hlw _) (pa c1 (by omega)))
    have a2 : c1 * u ≤ c1 * v := Nat.mul_le_mul_left _ huv'
    omega
  have h2 : R + 1 ≤ G := by
    have a1 : ld ≤ cD * v := by
      refine le_trans hld (le_trans (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ huv'))
      exact le_trans (Nat.pow_le_pow_left hlw _) (pa cD (by omega))
    have a2 : (n + 2) ^ 4 * X ≤ v := by
      rw [← hV]; refine Nat.mul_le_mul_right _ ?_
      exact le_trans (Nat.pow_le_pow_left hn _) (pa 4 (by omega))
    have a3 : 2000 * (n + 2) ^ 4 * X = 2000 * ((n + 2) ^ 4 * X) := by ring
    omega
  have h3 : m ≤ G * S := by
    have a1 : (n + 2) ^ 5 * X ≤ v := by
      rw [← hV]; refine Nat.mul_le_mul_right _ ?_
      exact le_trans (Nat.pow_le_pow_left hn _) (pa 5 (by omega))
    have a2 : 20000 * (n + 2) ^ 5 * X * S ≤ 20000 * v * S := by
      have e : 20000 * (n + 2) ^ 5 * X * S = 20000 * ((n + 2) ^ 5 * X) * S := by ring
      rw [e]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a1)
    have a3 : 20000 * v * S ≤ G * S := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBG : B ≤ G := by
    have : B * 1 * 1 ≤ B * u * X := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hX
    omega
  have hpow : ∀ k ≤ B, ∀ y, y ≤ G → y ^ k ≤ G ^ B := fun k hk y hy =>
    le_trans (Nat.pow_le_pow_left hy k) (Nat.pow_le_pow_right hG1 hk)
  have h4 : m * (Kv * (R + 1) ^ Kv) ≤ G * S * (B * G ^ B) :=
    Nat.mul_le_mul h3 (Nat.mul_le_mul (by omega) (hpow Kv (by omega) _ h2))
  have h5 : t3 ≤ B * G ^ B :=
    le_trans ht3 (Nat.mul_le_mul (by omega) (hpow c3 (by omega) _ (by omega)))
  have h6 : B * G ^ B ≤ G ^ (B + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hBG
  have h7 : G * S * (B * G ^ B) ≤ G ^ (B + 2) * S := by
    have : G * S * (B * G ^ B) ≤ G * S * G ^ (B + 1) := Nat.mul_le_mul_left _ h6
    have e : G * S * G ^ (B + 1) = G ^ (B + 2) * S := by ring
    omega
  have h8 : G ^ (B + 1) ≤ G ^ (B + 2) * S :=
    le_trans (Nat.pow_le_pow_right hG1 (by omega)) (Nat.le_mul_of_pos_right _ hS)
  have h9 : G ≤ G ^ (B + 2) * S :=
    le_trans (Nat.le_self_pow (show B + 2 ≠ 0 by omega) G) (Nat.le_mul_of_pos_right _ hS)
  have hfin : G ^ (B + 2) = B ^ (B + 2) * 9 ^ (B * (B + 2)) * E ^ (B * (B + 2)) * X ^ (B + 2) := by
    rw [← hGd, ← hU, mul_pow, mul_pow, ← pow_mul, mul_pow]; ring
  have e3 : 3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) * E ^ (B * (B + 2)) * X ^ (B + 2) * S =
      3 * (G ^ (B + 2) * S) := by rw [hfin]; ring
  rw [e3]
  omega
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM
attribute [fun_prop] Groundwork.PolyT.fst Groundwork.PolyT.snd Groundwork.PolyT.prodMk
  Groundwork.PolyT.comp Groundwork.PolyT.const P2M_Groundwork_PolyT_id__1c5d0f44cc8f
  P2M_Groundwork_PolyT_cons__3a60f43a3b86 P2M_Groundwork_PolyT_some__e6a32bd6af45
  P2M_Groundwork_PolyT_ite__226169acf219 P2M_Groundwork_PolyT_cond__4c673073da15
  Groundwork.PolyT.length
structure Ctx where
  d : Dat
  k : ℕ
  cur : Option SR
  buf : List SR
  P : ℕ
  j : ℕ
  last : Option SR
  lam : List ℕ
  tgt : SR
  res : List Bool
  done : Bool
abbrev Tup := Dat × ℕ × Option SR × List SR × ℕ × ℕ × Option SR × List ℕ × SR × List Bool × Bool
def Ctx.toT (c : Ctx) : Tup := (c.d, c.k, c.cur, c.buf, c.P, c.j, c.last, c.lam, c.tgt, c.res, c.done)
def ofT (t : Tup) : Ctx := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
  t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2⟩
instance : Enc Ctx := ⟨fun c => Enc.toV c.toT⟩
theorem wd_ctx (c : Ctx) : wd c = wd c.toT := rfl
theorem len_ctx (c : Ctx) : len c = len c.toT := rfl
theorem pt_toT : PolyT (fun c : Ctx => c.toT) := by
  obtain ⟨P, c, h1, h2⟩ := (P2M_Groundwork_PolyT_id__1c5d0f44cc8f : PolyT (fun x : Tup => x))
  exact ⟨P, c, fun x => h1 x.toT, fun x => h2 x.toT⟩
theorem pt_ofT : PolyT (fun t : Tup => ofT t) := by
  obtain ⟨P, c, h1, h2⟩ := (P2M_Groundwork_PolyT_id__1c5d0f44cc8f : PolyT (fun x : Tup => x))
  exact ⟨P, c, fun x => h1 x, fun x => h2 x⟩
variable {α : Type} [Enc α]
theorem pt_mk {f1 : α → Dat} {f2 : α → ℕ} {f3 : α → Option SR} {f4 : α → List SR}
    {f5 f6 : α → ℕ} {f7 : α → Option SR} {f8 : α → List ℕ} {f9 : α → SR} {f10 : α → List Bool}
    {f11 : α → Bool} (h1 : PolyT f1) (h2 : PolyT f2) (h3 : PolyT f3) (h4 : PolyT f4)
    (h5 : PolyT f5) (h6 : PolyT f6) (h7 : PolyT f7) (h8 : PolyT f8) (h9 : PolyT f9)
    (h10 : PolyT f10) (h11 : PolyT f11) :
    PolyT (fun x => Ctx.mk (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x) (f9 x)
      (f10 x) (f11 x)) := by
  have h := Groundwork.PolyT.prodMk h10 h11
  have h := Groundwork.PolyT.prodMk h9 h
  have h := Groundwork.PolyT.prodMk h8 h
  have h := Groundwork.PolyT.prodMk h7 h
  have h := Groundwork.PolyT.prodMk h6 h
  have h := Groundwork.PolyT.prodMk h5 h
  have h := Groundwork.PolyT.prodMk h4 h
  have h := Groundwork.PolyT.prodMk h3 h
  have h := Groundwork.PolyT.prodMk h2 h
  have h := Groundwork.PolyT.prodMk h1 h
  exact (Groundwork.PolyT.comp pt_ofT h).congr fun _ => rfl
attribute [fun_prop] pt_mk
@[fun_prop] theorem pt_d {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).d) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_k {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).k) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_cur {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).cur) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_buf {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).buf) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_P {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).P) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_j {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).j) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_last {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).last) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.2.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_lam {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).lam) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.2.2.2.1) (by fun_prop)
    (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_tgt {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).tgt) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.2.2.2.2.1)
    (by fun_prop) (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_res {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).res) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.2.2.2.2.2.1)
    (by fun_prop) (Groundwork.PolyT.comp pt_toT hf)
@[fun_prop] theorem pt_done {f : α → Ctx} (hf : PolyT f) : PolyT (fun x => (f x).done) :=
  Groundwork.PolyT.comp (g := fun x => (f x).toT) (f := fun t : Tup => t.2.2.2.2.2.2.2.2.2.2)
    (by fun_prop) (Groundwork.PolyT.comp pt_toT hf)
example : PolyT (fun c : Ctx => { c with k := c.k + 1 }) := by fun_prop
example : PolyT (fun c : Ctx => decide (c.k < c.d.n)) := by
  unfold Dat.n Dat.Amat; fun_prop
example : PolyT (fun c : Ctx => c.cur.isSome) := by fun_prop
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM
abbrev W := Option SR
abbrev Cf := Cfg Ctx W
abbrev Pr := Prog Ctx W
theorem pt_popg : PolyT (fun p : Ctx × W => { p.1 with cur := p.2 }) := by fun_prop
theorem pt_isCur : PolyT (fun c : Ctx => c.cur.isSome) := by fun_prop
def popCur (X : Slot) : Pr := .pop X (fun p => { p.1 with cur := p.2 }) pt_popg
def loopBody (X : Slot) (body : Pr) : Pr :=
  .loop (fun c => c.cur.isSome) pt_isCur (.seq body (popCur X))
def foreach (X : Slot) (body : Pr) : Pr := .seq (popCur X) (loopBody X body)
def setCur (c : Cf) (X : Slot) (l : List W) (w : W) : Cf :=
  { c.set X l with ctx := { c.ctx with cur := w } }
def feRun (X : Slot) (f : Cf → SR → Cf) (rest : List W) : Cf → List SR → Cf
  | c, [] => setCur c X rest none
  | c, x :: l => feRun X f rest (f (setCur c X (l.map some ++ none :: rest) (some x)) x) l
@[simp] theorem get_set_self (c : Cf) (X : Slot) (l : List W) : (c.set X l).get X = l := by
  cases X <;> rfl
@[simp] theorem set_ctx (c : Cf) (X : Slot) (l : List W) : (c.set X l).ctx = c.ctx := by
  cases X <;> rfl
@[simp] theorem setCur_ctx (c : Cf) (X : Slot) (l : List W) (w : W) :
    (setCur c X l w).ctx = { c.ctx with cur := w } := rfl
@[simp] theorem setCur_get (c : Cf) (X : Slot) (l : List W) (w : W) :
    (setCur c X l w).get X = l := by
  simp [setCur]; cases X <;> rfl
theorem exec_popCur {R : ℕ} (X : Slot) (c : Cf) (w : W) (rest : List W) (h : c.get X = w :: rest)
    (hc : len c.ctx ≤ R) (hw : len w ≤ R) : Exec R (popCur X) c 1 (setCur c X rest w) :=
  Exec.pop h hc hw
section foreach
variable {R B : ℕ} (X : Slot) (body : Pr) (f : Cf → SR → Cf) (Φ : Cf → Prop) (rest : List W)
theorem loop_exec (l0 : List SR)
    (hb : ∀ c x, x ∈ l0 → Φ c → c.ctx.cur = some x → ∃ n ≤ B, Exec R body c n (f c x))
    (hX : ∀ c x, x ∈ l0 → Φ c → c.ctx.cur = some x → (f c x).get X = c.get X)
    (hcur : ∀ c x, x ∈ l0 → Φ c → c.ctx.cur = some x → (f c x).ctx.cur = c.ctx.cur)
    (hΦf : ∀ c x, x ∈ l0 → Φ c → c.ctx.cur = some x → Φ (f c x))
    (hΦp : ∀ c l w, Φ c → Φ (setCur c X l w))
    (hR : ∀ c, Φ c → (c.ctx.cur = none ∨ ∃ x ∈ l0, c.ctx.cur = some x) → len c.ctx ≤ R)
    (hw : ∀ x ∈ l0, len (some x : W) ≤ R) (hn : len (none : W) ≤ R) :
    ∀ (l : List SR) (c : Cf) (x : SR), x ∈ l0 → (∀ y ∈ l, y ∈ l0) → Φ c → c.ctx.cur = some x →
      c.get X = l.map some ++ none :: rest →
      ∃ n ≤ (l.length + 1) * (B + 2) + 1, Exec R (loopBody X body) c n (feRun X f rest (f c x) l) := by
  intro l
  induction l with
  | nil =>
    intro c x hx _ hc hcx hcX
    obtain ⟨nb, hnb, hexb⟩ := hb c x hx hc hcx
    have hfX : (f c x).get X = none :: rest := by rw [hX c x hx hc hcx, hcX]; rfl
    have hfΦ := hΦf c x hx hc hcx
    have hfc : (f c x).ctx.cur = some x := by rw [hcur c x hx hc hcx, hcx]
    have hpop := exec_popCur (R := R) X (f c x) none rest hfX (hR _ hfΦ (Or.inr ⟨x, hx, hfc⟩)) hn
    have h2Φ := hΦp (f c x) rest none hfΦ
    have hF : Exec R (loopBody X body) (setCur (f c x) X rest none) 1 (setCur (f c x) X rest none) :=
      Exec.loopF (hR _ h2Φ (Or.inl rfl)) (by simp)
    refine ⟨nb + 1 + 1 + 1, by simp; omega, ?_⟩
    exact Exec.loopT (hR c hc (Or.inr ⟨x, hx, hcx⟩)) (by simp [hcx]) (Exec.seq hexb hpop) hF
  | cons y l ih =>
    intro c x hx hl hc hcx hcX
    obtain ⟨nb, hnb, hexb⟩ := hb c x hx hc hcx
    have hfX : (f c x).get X = some y :: (l.map some ++ none :: rest) := by
      rw [hX c x hx hc hcx, hcX]; rfl
    have hfΦ := hΦf c x hx hc hcx
    have hfc : (f c x).ctx.cur = some x := by rw [hcur c x hx hc hcx, hcx]
    have hy : y ∈ l0 := hl y (by simp)
    have hpop := exec_popCur (R := R) X (f c x) (some y) _ hfX (hR _ hfΦ (Or.inr ⟨x, hx, hfc⟩)) (hw y hy)
    obtain ⟨m, hm, hexm⟩ := ih (setCur (f c x) X (l.map some ++ none :: rest) (some y)) y hy
      (fun z hz => hl z (by simp [hz])) (hΦp _ _ _ hfΦ) rfl (by simp)
    refine ⟨nb + 1 + 1 + m, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · exact Exec.loopT (hR c hc (Or.inr ⟨x, hx, hcx⟩)) (by simp [hcx]) (Exec.seq hexb hpop) hexm
theorem foreach_exec (l : List SR)
    (hb : ∀ c x, x ∈ l → Φ c → c.ctx.cur = some x → ∃ n ≤ B, Exec R body c n (f c x))
    (hX : ∀ c x, x ∈ l → Φ c → c.ctx.cur = some x → (f c x).get X = c.get X)
    (hcur : ∀ c x, x ∈ l → Φ c → c.ctx.cur = some x → (f c x).ctx.cur = c.ctx.cur)
    (hΦf : ∀ c x, x ∈ l → Φ c → c.ctx.cur = some x → Φ (f c x))
    (hΦp : ∀ c l w, Φ c → Φ (setCur c X l w))
    (hR : ∀ c, Φ c → (c.ctx.cur = none ∨ ∃ x ∈ l, c.ctx.cur = some x) → len c.ctx ≤ R)
    (hw : ∀ x ∈ l, len (some x : W) ≤ R) (hn : len (none : W) ≤ R)
    (c : Cf) (hc : Φ c) (hc0 : len c.ctx ≤ R) (hcX : c.get X = l.map some ++ none :: rest) :
    ∃ n ≤ (l.length + 1) * (B + 3), Exec R (foreach X body) c n (feRun X f rest c l) := by
  cases l with
  | nil =>
    have hpop := exec_popCur (R := R) X c none rest (by simpa using hcX) hc0 hn
    have hF : Exec R (loopBody X body) (setCur c X rest none) 1 (setCur c X rest none) :=
      Exec.loopF (hR _ (hΦp _ _ _ hc) (Or.inl rfl)) (by simp)
    exact ⟨1 + 1, by simp only [List.length_nil]; omega, Exec.seq hpop hF⟩
  | cons x l =>
    have hpop := exec_popCur (R := R) X c (some x) _ (by simpa using hcX) hc0 (hw x (by simp))
    obtain ⟨m, hm, hexm⟩ := loop_exec X body f Φ rest (x :: l) hb hX hcur hΦf hΦp hR hw hn l
      (setCur c X (l.map some ++ none :: rest) (some x)) x (by simp) (fun z hz => by simp [hz])
      (hΦp _ _ _ hc) rfl (by simp)
    refine ⟨1 + m, ?_, Exec.seq hpop hexm⟩
    simp only [List.length_cons]; nlinarith
end foreach
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM
def e0 : SR := ([], [])
section wrappers
variable {α : Type} [Enc α]
theorem pt_comp1 {β γ : Type} [Enc β] [Enc γ] {F : β → γ} {f : α → β} (hF : PolyT F) (hf : PolyT f) :
    PolyT (fun x => F (f x)) := Groundwork.PolyT.comp hF hf
@[fun_prop] theorem pt_n' {f : α → Dat} (hf : PolyT f) : PolyT (fun x => (f x).n) := by
  unfold Dat.n Dat.Amat; fun_prop
@[fun_prop] theorem pt_trivYes' {f : α → Dat} (hf : PolyT f) : PolyT (fun x => trivYes (f x)) :=
  pt_comp1 pt_trivYes hf
@[fun_prop] theorem pt_trivNo' {f : α → Dat} (hf : PolyT f) : PolyT (fun x => trivNo (f x)) :=
  pt_comp1 pt_trivNo hf
@[fun_prop] theorem pt_initR' {f : α → Dat} (hf : PolyT f) : PolyT (fun x => initR (f x)) :=
  pt_comp1 pt_initR hf
@[fun_prop] theorem pt_idSched' {f : α → Dat} (hf : PolyT f) :
    PolyT (fun x => encSchedL (List.range (f x).n)) :=
  pt_comp1 (F := fun d : Dat => encSchedL (List.range d.n)) pt_idSched hf
@[fun_prop] theorem pt_encSchedL' {f : α → List ℕ} (hf : PolyT f) : PolyT (fun x => encSchedL (f x)) :=
  pt_comp1 pt_encSchedL hf
@[fun_prop] theorem pt_datOf' {f : α → List Bool} (hf : PolyT f) : PolyT (fun x => datOf (f x)) :=
  pt_comp1 pt_datOf hf
@[fun_prop] theorem pt_serLen' {f : α → SR} (hf : PolyT f) : PolyT (fun x => (ser (f x)).length) :=
  pt_comp1 (F := fun x : SR => (ser x).length) pt_serLen hf
@[fun_prop] theorem pt_succR' {f : α → Dat} {g : α → ℕ} {h : α → SR} (hf : PolyT f) (hg : PolyT g)
    (hh : PolyT h) : PolyT (fun x => succR (f x) (g x) (h x)) :=
  pt_comp1 (F := fun p : Dat × ℕ × SR => succR p.1 p.2.1 p.2.2) (f := fun x => (f x, g x, h x))
    pt_succR (Groundwork.PolyT.prodMk hf (Groundwork.PolyT.prodMk hg hh))
@[fun_prop] theorem pt_stepsTo' {f : α → Dat} {g : α → ℕ} {h h' : α → SR} (hf : PolyT f) (hg : PolyT g)
    (hh : PolyT h) (hh' : PolyT h') : PolyT (fun x => stepsTo (f x) (g x) (h x) (h' x)) :=
  pt_comp1 (F := fun p : Dat × ℕ × SR × SR => stepsTo p.1 p.2.1 p.2.2.1 p.2.2.2)
    (f := fun x => (f x, g x, h x, h' x)) pt_stepsTo
    (Groundwork.PolyT.prodMk hf (Groundwork.PolyT.prodMk hg (Groundwork.PolyT.prodMk hh hh')))
@[fun_prop] theorem pt_keyBit' {g : α → ℕ} {h : α → SR} (hg : PolyT g) (hh : PolyT h) :
    PolyT (fun x => keyBit (g x) (h x)) :=
  pt_comp1 (F := fun p : ℕ × SR => keyBit p.1 p.2) (f := fun x => (g x, h x)) pt_keyBit
    (Groundwork.PolyT.prodMk hg hh)
@[fun_prop] theorem pt_eqSR' {h h' : α → SR} (hh : PolyT h) (hh' : PolyT h') :
    PolyT (fun x => decide (h x = h' x)) :=
  pt_comp1 (F := fun p : SR × SR => decide (p.1 = p.2)) (f := fun x => (h x, h' x)) pt_eqSR
    (Groundwork.PolyT.prodMk hh hh')
end wrappers
def tY (c : Ctx) : Bool := trivYes c.d
def tN (c : Ctx) : Bool := trivNo c.d
def fSetYes (c : Ctx) : Ctx := { c with res := true :: encSchedL (List.range c.d.n) }
def fSetNo (c : Ctx) : Ctx := { c with res := [false] }
def hNone (c : Ctx) : Ctx × W := (c, none)
def hInit (c : Ctx) : Ctx × W := (c, some (initR c.d))
def tK (c : Ctx) : Bool := decide (c.k < c.d.n)
def fResetP (c : Ctx) : Ctx := { c with P := 0 }
def fSetBuf (c : Ctx) : Ctx := { c with buf := succR c.d c.k (c.cur.getD e0) }
def tBuf (c : Ctx) : Bool := !c.buf.isEmpty
def hBuf (c : Ctx) : Ctx × W :=
  ({ c with buf := c.buf.tail, P := max c.P (ser (c.buf.headD e0)).length }, some (c.buf.headD e0))
def hCur (c : Ctx) : Ctx × W := (c, c.cur)
def fSetJ (c : Ctx) : Ctx := { c with j := c.P }
def tJ (c : Ctx) : Bool := decide (0 < c.j)
def fDecJ (c : Ctx) : Ctx := { c with j := c.j - 1 }
def tKey (c : Ctx) : Bool := keyBit c.j (c.cur.getD e0)
def fResetLast (c : Ctx) : Ctx := { c with last := none }
def tSame (c : Ctx) : Bool :=
  (c.last.isSome && c.cur.isSome && decide (c.last.getD e0 = c.cur.getD e0)) ||
    (!c.last.isSome && !c.cur.isSome)
def hDedup (c : Ctx) : Ctx × W := ({ c with last := c.cur }, c.cur)
def fId (c : Ctx) : Ctx := c
def fIncK (c : Ctx) : Ctx := { c with k := c.k + 1 }
def fStartBT (c : Ctx) : Ctx := { c with tgt := c.cur.getD e0, lam := [] }
def tKpos (c : Ctx) : Bool := decide (0 < c.k)
def fDecK (c : Ctx) : Ctx := { c with k := c.k - 1, done := false }
def tFound (c : Ctx) : Bool := !c.done && !(stepsTo c.d c.k (c.cur.getD e0) c.tgt).isEmpty
def fFound (c : Ctx) : Ctx :=
  { c with lam := (stepsTo c.d c.k (c.cur.getD e0) c.tgt).headD 0 :: c.lam, tgt := c.cur.getD e0,
           done := true }
def fSetRes (c : Ctx) : Ctx := { c with res := true :: encSchedL c.lam }
theorem pt_tY : PolyT tY := by unfold tY; fun_prop
theorem pt_tN : PolyT tN := by unfold tN; fun_prop
theorem pt_fSetYes : PolyT fSetYes := by unfold fSetYes; fun_prop
theorem pt_fSetNo : PolyT fSetNo := by unfold fSetNo; fun_prop
theorem pt_hNone : PolyT hNone := by unfold hNone; fun_prop
theorem pt_hInit : PolyT hInit := by unfold hInit; fun_prop
theorem pt_tK : PolyT tK := by unfold tK; fun_prop
theorem pt_fResetP : PolyT fResetP := by unfold fResetP; fun_prop
theorem pt_fSetBuf : PolyT fSetBuf := by unfold fSetBuf; fun_prop
theorem pt_tBuf : PolyT tBuf := by unfold tBuf; fun_prop
theorem pt_hBuf : PolyT hBuf := by unfold hBuf; fun_prop
theorem pt_hCur : PolyT hCur := by unfold hCur; fun_prop
theorem pt_fSetJ : PolyT fSetJ := by unfold fSetJ; fun_prop
theorem pt_tJ : PolyT tJ := by unfold tJ; fun_prop
theorem pt_fDecJ : PolyT fDecJ := by unfold fDecJ; fun_prop
theorem pt_tKey : PolyT tKey := by unfold tKey; fun_prop
theorem pt_fResetLast : PolyT fResetLast := by unfold fResetLast; fun_prop
theorem pt_tSame : PolyT tSame := by unfold tSame; fun_prop
theorem pt_hDedup : PolyT hDedup := by unfold hDedup; fun_prop
theorem pt_fId : PolyT fId := by unfold fId; fun_prop
theorem pt_fIncK : PolyT fIncK := by unfold fIncK; fun_prop
theorem pt_fStartBT : PolyT fStartBT := by unfold fStartBT; fun_prop
theorem pt_tKpos : PolyT tKpos := by unfold tKpos; fun_prop
theorem pt_fDecK : PolyT fDecK := by unfold fDecK; fun_prop
theorem pt_tFound : PolyT tFound := by unfold tFound; fun_prop
theorem pt_fFound : PolyT fFound := by unfold fFound; fun_prop
theorem pt_fSetRes : PolyT fSetRes := by unfold fSetRes; fun_prop
def skipP : Pr := .upd fId pt_fId
def pushNone (X : Slot) : Pr := .push X hNone pt_hNone
def pushCur (X : Slot) : Pr := .push X hCur pt_hCur
def bufLoop : Pr := .loop tBuf pt_tBuf (.push .B hBuf pt_hBuf)
def expandBody : Pr := .seq (.upd fSetBuf pt_fSetBuf) (.seq bufLoop (pushCur .M))
def splitBody : Pr := .ite tKey pt_tKey (pushCur .M) (pushCur .A)
def pass : Pr :=
  .seq (pushNone .A) (.seq (pushNone .M) (.seq (foreach .B splitBody)
    (.seq (pushNone .B) (.seq (foreach .M (pushCur .B)) (foreach .A (pushCur .B))))))
def radix : Pr := .seq (.upd fSetJ pt_fSetJ) (.loop tJ pt_tJ (.seq (.upd fDecJ pt_fDecJ) pass))
def dedupBody : Pr := .ite tSame pt_tSame skipP (.push .A hDedup pt_hDedup)
def dedup : Pr := .seq (pushNone .A) (.seq (.upd fResetLast pt_fResetLast) (foreach .B dedupBody))
def layer : Pr :=
  .seq (pushNone .M) (.seq (pushNone .B) (.seq (.upd fResetP pt_fResetP)
    (.seq (foreach .A expandBody) (.seq radix (.seq dedup (.upd fIncK pt_fIncK))))))
def layers : Pr := .loop tK pt_tK layer
def scanBody : Pr := .ite tFound pt_tFound (.upd fFound pt_fFound) skipP
def btIter : Pr := .seq (.upd fDecK pt_fDecK) (foreach .M scanBody)
def yesBr : Pr :=
  .seq (.upd fStartBT pt_fStartBT) (.seq (foreach .A skipP)
    (.seq (.loop tKpos pt_tKpos btIter) (.upd fSetRes pt_fSetRes)))
def noBr : Pr :=
  .seq (.upd fSetNo pt_fSetNo) (.loop tKpos pt_tKpos (.seq (.upd fDecK pt_fDecK) (foreach .M skipP)))
def final : Pr := .seq (popCur .A) (.ite (fun c => c.cur.isSome) pt_isCur yesBr noBr)
def dpMain : Pr := .seq (pushNone .A) (.seq (.push .A hInit pt_hInit) (.seq layers final))
def prog : Pr :=
  .ite tY pt_tY (.upd fSetYes pt_fSetYes) (.ite tN pt_tN (.upd fSetNo pt_fSetNo) dpMain)
def initCtx (w : List Bool) : Ctx := ⟨datOf w, 0, none, [], 0, 0, none, [], e0, [], false⟩
theorem pt_initCtx : PolyT initCtx := by unfold initCtx; fun_prop
theorem pt_resF : PolyT (fun c : Ctx => c.res) := by fun_prop
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM
structure Prm where
  n : ℕ
  Bs : ℕ
  Rd : ℕ
  Rres : ℕ
  R : ℕ
structure Bd (p : Prm) (c : Ctx) : Prop where
  d : len c.d ≤ p.Rd
  k : c.k ≤ p.n
  buf : ∀ x ∈ c.buf, len x ≤ p.Bs
  bufl : c.buf.length ≤ p.n + 1
  P : c.P ≤ 4 * p.Bs
  j : c.j ≤ 4 * p.Bs
  last : ∀ x, c.last = some x → len x ≤ p.Bs
  laml : c.lam.length ≤ p.n
  lam : ∀ t ∈ c.lam, t ≤ p.n
  tgt : len c.tgt ≤ p.Bs
  res : c.res.length ≤ p.Rres
def CurOK (p : Prm) (c : Ctx) : Prop := ∀ x, c.cur = some x → len x ≤ p.Bs
structure PrmOK (p : Prm) : Prop where
  ctx : ∀ c, Bd p c → CurOK p c → len c ≤ p.R
  some : ∀ x : SR, len x ≤ p.Bs → len (some x : W) ≤ p.R
  none : len (none : W) ≤ p.R
theorem Bd_cur (p : Prm) {c : Ctx} (w : Option SR) (h : Bd p c) : Bd p { c with cur := w } :=
  ⟨h.d, h.k, h.buf, h.bufl, h.P, h.j, h.last, h.laml, h.lam, h.tgt, h.res⟩
theorem CurOK_none (p : Prm) (c : Ctx) : CurOK p { c with cur := none } := by
  intro x hx; cases hx
theorem CurOK_some (p : Prm) (c : Ctx) (x : SR) (hx : len x ≤ p.Bs) : CurOK p { c with cur := some x } := by
  intro y hy; cases hy; exact hx
theorem exec_congr {R : ℕ} {p : Pr} {c c' c'' : Cf} {n : ℕ} (h : Exec R p c n c') (e : c' = c'') :
    Exec R p c n c'' := e ▸ h
def pmax (P : ℕ) (l : List SR) : ℕ := l.foldl (fun q y => max q (ser y).length) P
@[simp] theorem pmax_nil (P : ℕ) : pmax P [] = P := rfl
theorem pmax_append (P : ℕ) (a b : List SR) : pmax P (a ++ b) = pmax (pmax P a) b := by
  simp [pmax, List.foldl_append]
theorem pmax_le (P B : ℕ) (l : List SR) (hP : P ≤ B) (hl : ∀ y ∈ l, (ser y).length ≤ B) :
    pmax P l ≤ B := by
  induction l generalizing P with
  | nil => simpa [pmax] using hP
  | cons y l ih =>
    simp only [pmax, List.foldl_cons] at *
    exact ih _ (max_le hP (hl y (by simp))) (fun z hz => hl z (by simp [hz]))
theorem le_pmax (P : ℕ) (l : List SR) : P ≤ pmax P l ∧ ∀ y ∈ l, (ser y).length ≤ pmax P l := by
  induction l generalizing P with
  | nil => simp [pmax]
  | cons y l ih =>
    simp only [pmax, List.foldl_cons, List.mem_cons] at *
    obtain ⟨h1, h2⟩ := ih (max P (ser y).length)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro z (rfl | hz)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 z hz
def fExp (c : Cf) (x : SR) : Cf :=
  ⟨{ c.ctx with buf := [], P := pmax c.ctx.P (succR c.ctx.d c.ctx.k x) }, c.A,
    (succR c.ctx.d c.ctx.k x).reverse.map some ++ c.B, some x :: c.M⟩
theorem succR_length (d : Dat) (k : ℕ) (x : SR) : (succR d k x).length ≤ d.n + 1 := by
  unfold succR
  refine le_trans (List.length_filterMap_le _ _) ?_
  simp [Dat.Lc]
theorem feRun_exp : ∀ (l : List SR) (cx : Ctx) (A B M : List W) (rest : List W),
    feRun .A fExp rest ⟨cx, A, B, M⟩ l =
      ⟨{ cx with cur := none, buf := (if l = [] then cx.buf else []), P := pmax cx.P (l.flatMap (succR cx.d cx.k)) }, rest,
        (l.flatMap (succR cx.d cx.k)).reverse.map some ++ B, l.reverse.map some ++ M⟩ := by
  intro l
  induction l with
  | nil => intro cx A B M rest; simp [feRun, setCur, Cfg.set, pmax]
  | cons x l ih =>
    intro cx A B M rest
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .A (l.map some ++ none :: rest) (some x) =
      ⟨{ cx with cur := some x }, l.map some ++ none :: rest, B, M⟩ from rfl]
    simp only [fExp]
    rw [ih]
    by_cases hl : l = [] <;> simp [hl, pmax_append, List.flatMap_cons]
section
variable (p : Prm) (hp : PrmOK p)
include hp
theorem lenR (c : Ctx) (h : Bd p c) (hc : CurOK p c) : len c ≤ p.R := hp.ctx c h hc
theorem bufLoop_exec : ∀ (bl : List SR) (cx : Ctx) (A B M : List W), Bd p cx → CurOK p cx →
    cx.buf = bl →
    ∃ m ≤ 2 * bl.length + 1, Exec p.R bufLoop ⟨cx, A, B, M⟩ m
      ⟨{ cx with buf := [], P := pmax cx.P bl }, A, bl.reverse.map some ++ B, M⟩ := by
  intro bl
  induction bl with
  | nil =>
    intro cx A B M h hc hb
    refine ⟨1, le_refl _, exec_congr (Exec.loopF (lenR p hp cx h hc) (by simp [tBuf, hb])) ?_⟩
    cases cx; simp_all [pmax]
  | cons y bl ih =>
    intro cx A B M h hc hb
    have hy : len y ≤ p.Bs := h.buf y (by simp [hb])
    have h1 : Bd p { cx with buf := bl, P := max cx.P (ser y).length } :=
      { h with
        buf := fun x hx => h.buf x (by simp [hb, hx])
        bufl := by have := h.bufl; simp [hb] at this; simp; omega
        P := max_le h.P (le_trans (ser_length_le y) (by omega)) }
    have hpush : Exec p.R (.push .B hBuf pt_hBuf) ⟨cx, A, B, M⟩ 1
        ⟨{ cx with buf := bl, P := max cx.P (ser y).length }, A, some y :: B, M⟩ :=
      exec_congr (Exec.push (lenR p hp cx h hc)) (by simp [hBuf, hb, Cfg.set, Cfg.get])
    obtain ⟨m, hm, hex⟩ := ih { cx with buf := bl, P := max cx.P (ser y).length } A (some y :: B) M
      h1 hc rfl
    refine ⟨1 + 1 + m, by simp; omega, ?_⟩
    refine exec_congr (Exec.loopT (lenR p hp cx h hc) (by simp [tBuf, hb]) hpush hex) ?_
    simp [pmax]
theorem expandBody_exec (cx : Ctx) (A B M : List W) (x : SR) (h : Bd p cx) (hbuf : cx.buf = [])
    (hcur : cx.cur = some x) (hx : len x ≤ p.Bs) (hn : cx.d.n ≤ p.n)
    (hs : ∀ y ∈ succR cx.d cx.k x, len y ≤ p.Bs) :
    ∃ m ≤ 2 * p.n + 6, Exec p.R expandBody ⟨cx, A, B, M⟩ m (fExp ⟨cx, A, B, M⟩ x) := by
  have hc : CurOK p cx := by intro y hy; rw [hcur] at hy; cases hy; exact hx
  have hupd : Exec p.R (.upd fSetBuf pt_fSetBuf) ⟨cx, A, B, M⟩ 1
      ⟨{ cx with buf := succR cx.d cx.k x }, A, B, M⟩ :=
    exec_congr (Exec.upd (lenR p hp cx h hc)) (by simp [fSetBuf, hcur])
  have h1 : Bd p { cx with buf := succR cx.d cx.k x } :=
    { h with
      buf := hs
      bufl := le_trans (succR_length _ _ _) (by omega) }
  obtain ⟨m, hm, hex⟩ := bufLoop_exec p hp (succR cx.d cx.k x) { cx with buf := succR cx.d cx.k x } A B M
    h1 hc rfl
  have h2 : Bd p { cx with buf := [], P := pmax cx.P (succR cx.d cx.k x) } :=
    { h with
        buf := (by simp)
        bufl := (by simp)
        P := pmax_le _ _ _ h.P (fun y hy => le_trans (ser_length_le y) (by have := hs y hy; omega)) }
  have hpush : Exec p.R (pushCur .M)
      ⟨{ cx with buf := [], P := pmax cx.P (succR cx.d cx.k x) }, A,
        (succR cx.d cx.k x).reverse.map some ++ B, M⟩ 1 (fExp ⟨cx, A, B, M⟩ x) :=
    exec_congr (Exec.push (lenR p hp _ h2 hc)) (by simp [hCur, fExp, hcur, Cfg.set, Cfg.get])
  have hm' : m ≤ 2 * (p.n + 1) + 1 := le_trans hm (by have := succR_length cx.d cx.k x; omega)
  exact ⟨1 + (m + 1), by omega, Exec.seq hupd (Exec.seq hex hpush)⟩
theorem expand_exec (l : List SR) (cx : Ctx) (B M : List W) (h : Bd p cx) (hc : CurOK p cx)
    (hbuf : cx.buf = []) (hn : cx.d.n ≤ p.n)
    (hl : ∀ x ∈ l, len x ≤ p.Bs) (hs : ∀ x ∈ l, ∀ y ∈ succR cx.d cx.k x, len y ≤ p.Bs) :
    ∃ m ≤ (l.length + 1) * (2 * p.n + 9),
      Exec p.R (foreach .A expandBody) ⟨cx, l.map some ++ [none], B, M⟩ m
        ⟨{ cx with cur := none, P := pmax cx.P (l.flatMap (succR cx.d cx.k)) }, [],
          (l.flatMap (succR cx.d cx.k)).reverse.map some ++ B, l.reverse.map some ++ M⟩ := by
  let Φ : Cf → Prop := fun c => c.ctx.d = cx.d ∧ c.ctx.k = cx.k ∧ c.ctx.buf = [] ∧ Bd p c.ctx
  obtain ⟨m, hm, hex⟩ := foreach_exec (R := p.R) (B := 2 * p.n + 6) .A expandBody fExp Φ [] l
    (fun c x hx hΦ hcur => by
      obtain ⟨cx', A', B', M'⟩ := c
      obtain ⟨hd, hk, hb, hB⟩ := hΦ
      simp only at hd hk hb hcur
      exact expandBody_exec p hp cx' A' B' M' x hB hb hcur (hl x hx) (by rw [hd]; exact hn)
        (by rw [hd, hk]; exact hs x hx))
    (fun c x _ _ _ => rfl) (fun c x _ _ _ => rfl)
    (fun c x hx hΦ hcur => by
      obtain ⟨hd, hk, hb, hB⟩ := hΦ
      refine ⟨hd, hk, rfl, { hB with
        buf := (by simp [fExp])
        bufl := (by simp [fExp])
        P := pmax_le _ _ _ hB.P (fun y hy => le_trans (ser_length_le y) (by
          have := hs x hx y (by rw [← hd, ← hk]; exact hy); omega)) }⟩)
    (fun c l w hΦ => by
      obtain ⟨hd, hk, hb, hB⟩ := hΦ
      exact ⟨hd, hk, hb, Bd_cur p _ hB⟩)
    (fun c hΦ hcur => lenR p hp _ hΦ.2.2.2 (by
      rcases hcur with h0 | ⟨x, hx, h0⟩
      · intro y hy; rw [h0] at hy; cases hy
      · intro y hy; rw [h0] at hy; cases hy; exact hl x hx))
    (fun x hx => hp.some x (hl x hx)) hp.none ⟨cx, l.map some ++ [none], B, M⟩
    ⟨rfl, rfl, hbuf, h⟩ (lenR p hp cx h hc) rfl
  refine ⟨m, by nlinarith, exec_congr hex ?_⟩
  rw [feRun_exp]
  by_cases hl0 : l = [] <;> simp [hl0, hbuf]
end
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM
def fSplit (c : Cf) (x : SR) : Cf :=
  if keyBit c.ctx.j x then ⟨c.ctx, c.A, c.B, some x :: c.M⟩ else ⟨c.ctx, some x :: c.A, c.B, c.M⟩
def fToB (c : Cf) (x : SR) : Cf := ⟨c.ctx, c.A, some x :: c.B, c.M⟩
def fSkip (c : Cf) (_ : SR) : Cf := c
theorem feRun_split : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W),
    feRun .B fSplit rest ⟨cx, A, B, M⟩ t =
      ⟨{ cx with cur := none }, (t.filter (fun x => !keyBit cx.j x)).reverse.map some ++ A, rest,
        (t.filter (fun x => keyBit cx.j x)).reverse.map some ++ M⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest; simp [feRun, setCur, Cfg.set]
  | cons x t ih =>
    intro cx A B M rest
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .B (t.map some ++ none :: rest) (some x) =
      ⟨{ cx with cur := some x }, A, t.map some ++ none :: rest, M⟩ from rfl]
    by_cases hk : keyBit cx.j x = true
    · simp only [fSplit, hk, if_true]; rw [ih]; simp [hk]
    · simp only [fSplit, hk]; rw [ih]; simp [hk]
theorem feRun_toB_M : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W),
    feRun .M fToB rest ⟨cx, A, B, M⟩ t = ⟨{ cx with cur := none }, A, t.reverse.map some ++ B, rest⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest; simp [feRun, setCur, Cfg.set]
  | cons x t ih =>
    intro cx A B M rest
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .M (t.map some ++ none :: rest) (some x) =
      ⟨{ cx with cur := some x }, A, B, t.map some ++ none :: rest⟩ from rfl]
    simp only [fToB]; rw [ih]; simp
theorem feRun_toB_A : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W),
    feRun .A fToB rest ⟨cx, A, B, M⟩ t = ⟨{ cx with cur := none }, rest, t.reverse.map some ++ B, M⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest; simp [feRun, setCur, Cfg.set]
  | cons x t ih =>
    intro cx A B M rest
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .A (t.map some ++ none :: rest) (some x) =
      ⟨{ cx with cur := some x }, t.map some ++ none :: rest, B, M⟩ from rfl]
    simp only [fToB]; rw [ih]; simp
theorem feRun_skip (X : Slot) : ∀ (t : List SR) (c : Cf) (rest : List W),
    feRun X fSkip rest c t = setCur c X rest none := by
  intro t
  induction t with
  | nil => intro c rest; rfl
  | cons x t ih =>
    intro c rest
    simp only [feRun, fSkip]; rw [ih]
    cases c; cases X <;> rfl
def ddf : Option SR → List SR → List SR
  | _, [] => []
  | o, x :: l => if o = some x then ddf o l else x :: ddf (some x) l
def ddLast : Option SR → List SR → Option SR
  | o, [] => o
  | o, x :: l => if o = some x then ddLast o l else ddLast (some x) l
theorem destutter'_eq (a : SR) (l : List SR) : List.destutter' (· ≠ ·) a l = a :: ddf (some a) l := by
  induction l generalizing a with
  | nil => rfl
  | cons h l ih =>
    rw [List.destutter'_cons]
    by_cases hah : a = h
    · subst hah; simp [ddf, ih]
    · simp [hah, ddf, ih]
theorem ddf_none (l : List SR) : ddf none l = dedupAdj l := by
  cases l with
  | nil => rfl
  | cons h l => simp [dedupAdj, List.destutter_cons', destutter'_eq, ddf]
def fDd (c : Cf) (x : SR) : Cf :=
  if c.ctx.last = some x then c else ⟨{ c.ctx with last := some x }, some x :: c.A, c.B, c.M⟩
theorem feRun_dd : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W),
    feRun .B fDd rest ⟨cx, A, B, M⟩ t =
      ⟨{ cx with cur := none, last := ddLast cx.last t }, (ddf cx.last t).reverse.map some ++ A, rest, M⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest; simp [feRun, setCur, Cfg.set, ddf, ddLast]
  | cons x t ih =>
    intro cx A B M rest
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .B (t.map some ++ none :: rest) (some x) =
      ⟨{ cx with cur := some x }, A, t.map some ++ none :: rest, M⟩ from rfl]
    by_cases hk : cx.last = some x
    · simp only [fDd, hk, if_true]; rw [ih]; simp [hk, ddf, ddLast]
    · simp only [fDd, hk, if_false]; rw [ih]; simp [hk, ddf, ddLast]
theorem tSame_eq (c : Ctx) (x : SR) (h : c.cur = some x) : tSame c = decide (c.last = some x) := by
  unfold tSame; rw [h]
  cases hl : c.last with
  | none => simp
  | some y => simp [e0]
theorem rpass_perm (j : ℕ) (t : List SR) : (rpass j t).Perm t := by
  unfold rpass
  exact List.perm_append_comm.trans (List.filter_append_perm _ _)
section
variable (p : Prm) (hp : PrmOK p)
include hp
theorem exec_pushCur_B (cx : Ctx) (A B M : List W) (x : SR) (hcur : cx.cur = some x) (h : Bd p cx)
    (hx : len x ≤ p.Bs) : Exec p.R (pushCur .B) ⟨cx, A, B, M⟩ 1 ⟨cx, A, some x :: B, M⟩ :=
  exec_congr (Exec.push (lenR p hp cx h (by intro y hy; rw [hcur] at hy; cases hy; exact hx)))
    (by simp [hCur, hcur, Cfg.set, Cfg.get])
theorem exec_pushNone (X : Slot) (c : Cf) (h : Bd p c.ctx) (hc : CurOK p c.ctx) :
    Exec p.R (pushNone X) c 1 (c.set X (none :: c.get X)) :=
  exec_congr (Exec.push (lenR p hp _ h hc)) (by cases c; cases X <;> rfl)
def Small (p : Prm) (t : List SR) : Prop := ∀ x ∈ t, len x ≤ p.Bs
theorem move_exec_M (t : List SR) (cx : Ctx) (A B rest : List W) (h : Bd p cx) (hc : CurOK p cx)
    (ht : Small p t) :
    ∃ m ≤ (t.length + 1) * 4, Exec p.R (foreach .M (pushCur .B)) ⟨cx, A, B, t.map some ++ none :: rest⟩ m
      ⟨{ cx with cur := none }, A, t.reverse.map some ++ B, rest⟩ := by
  obtain ⟨m, hm, hex⟩ := foreach_exec (R := p.R) (B := 1) .M (pushCur .B) fToB (fun c => Bd p c.ctx) rest t
    (fun c x hx hΦ hcur => by
      obtain ⟨cx', A', B', M'⟩ := c
      exact ⟨1, le_refl _, exec_pushCur_B p hp cx' A' B' M' x hcur hΦ (ht x hx)⟩)
    (fun c x _ _ _ => rfl) (fun c x _ _ _ => rfl) (fun c x _ hΦ _ => hΦ)
    (fun c l w hΦ => Bd_cur p _ hΦ)
    (fun c hΦ hcur => lenR p hp _ hΦ (by
      rcases hcur with h0 | ⟨x, hx, h0⟩
      · intro y hy; rw [h0] at hy; cases hy
      · intro y hy; rw [h0] at hy; cases hy; exact ht x hx))
    (fun x hx => hp.some x (ht x hx)) hp.none ⟨cx, A, B, t.map some ++ none :: rest⟩ h (lenR p hp cx h hc) rfl
  exact ⟨m, by simpa using hm, exec_congr hex (feRun_toB_M t cx A B _ rest)⟩
theorem move_exec_A (t : List SR) (cx : Ctx) (B M rest : List W) (h : Bd p cx) (hc : CurOK p cx)
    (ht : Small p t) :
    ∃ m ≤ (t.length + 1) * 4, Exec p.R (foreach .A (pushCur .B)) ⟨cx, t.map some ++ none :: rest, B, M⟩ m
      ⟨{ cx with cur := none }, rest, t.reverse.map some ++ B, M⟩ := by
  obtain ⟨m, hm, hex⟩ := foreach_exec (R := p.R) (B := 1) .A (pushCur .B) fToB (fun c => Bd p c.ctx) rest t
    (fun c x hx hΦ hcur => by
      obtain ⟨cx', A', B', M'⟩ := c
      exact ⟨1, le_refl _, exec_pushCur_B p hp cx' A' B' M' x hcur hΦ (ht x hx)⟩)
    (fun c x _ _ _ => rfl) (fun c x _ _ _ => rfl) (fun c x _ hΦ _ => hΦ)
    (fun c l w hΦ => Bd_cur p _ hΦ)
    (fun c hΦ hcur => lenR p hp _ hΦ (by
      rcases hcur with h0 | ⟨x, hx, h0⟩
      · intro y hy; rw [h0] at hy; cases hy
      · intro y hy; rw [h0] at hy; cases hy; exact ht x hx))
    (fun x hx => hp.some x (ht x hx)) hp.none ⟨cx, t.map some ++ none :: rest, B, M⟩ h (lenR p hp cx h hc) rfl
  exact ⟨m, by simpa using hm, exec_congr hex (feRun_toB_A t cx _ B M rest)⟩
theorem split_exec (t : List SR) (cx : Ctx) (A M : List W) (h : Bd p cx) (hc : CurOK p cx)
    (ht : Small p t) :
    ∃ m ≤ (t.length + 1) * 5, Exec p.R (foreach .B splitBody) ⟨cx, A, t.map some ++ [none], M⟩ m
      ⟨{ cx with cur := none }, (t.filter (fun x => !keyBit cx.j x)).reverse.map some ++ A, [],
        (t.filter (fun x => keyBit cx.j x)).reverse.map some ++ M⟩ := by
  obtain ⟨m, hm, hex⟩ := foreach_exec (R := p.R) (B := 2) .B splitBody fSplit (fun c => Bd p c.ctx) [] t
    (fun c x hx hΦ hcur => by
      obtain ⟨cx', A', B', M'⟩ := c
      simp only at hcur hΦ
      have hc' : CurOK p cx' := by intro y hy; rw [hcur] at hy; cases hy; exact ht x hx
      have hkey : tKey cx' = keyBit cx'.j x := by simp [tKey, hcur]
      by_cases hk : keyBit cx'.j x = true
      · refine ⟨1 + 1, le_refl _, exec_congr (Exec.iteT (lenR p hp _ hΦ hc') (by rw [hkey, hk])
          (Exec.push (lenR p hp _ hΦ hc'))) ?_⟩
        simp [fSplit, hk, hCur, hcur, Cfg.set, Cfg.get]
      · refine ⟨1 + 1, le_refl _, exec_congr (Exec.iteF (lenR p hp _ hΦ hc') (by rw [hkey]; simpa using hk)
          (Exec.push (lenR p hp _ hΦ hc'))) ?_⟩
        simp [fSplit, hk, hCur, hcur, Cfg.set, Cfg.get])
    (fun c x _ _ _ => by unfold fSplit; split <;> rfl)
    (fun c x _ _ _ => by unfold fSplit; split <;> rfl)
    (fun c x _ hΦ _ => by unfold fSplit; split <;> exact hΦ)
    (fun c l w hΦ => Bd_cur p _ hΦ)
    (fun c hΦ hcur => lenR p hp _ hΦ (by
      rcases hcur with h0 | ⟨x, hx, h0⟩
      · intro y hy; rw [h0] at hy; cases hy
      · intro y hy; rw [h0] at hy; cases hy; exact ht x hx))
    (fun x hx => hp.some x (ht x hx)) hp.none ⟨cx, A, t.map some ++ [none], M⟩ h (lenR p hp cx h hc) rfl
  exact ⟨m, by simpa using hm, exec_congr hex (feRun_split t cx A _ M [])⟩
theorem pass_exec (t : List SR) (cx : Ctx) (M : List W) (h : Bd p cx) (hc : CurOK p cx)
    (ht : Small p t) :
    ∃ m ≤ 9 * t.length + 16, Exec p.R pass ⟨cx, [], t.map some ++ [none], M⟩ m
      ⟨{ cx with cur := none }, [], (rpass cx.j t).map some ++ [none], M⟩ := by
  have hc0 : CurOK p { cx with cur := none } := CurOK_none p cx
  have h0 : Bd p { cx with cur := none } := Bd_cur p _ h
  have e1 := exec_pushNone p hp .A ⟨cx, [], t.map some ++ [none], M⟩ h hc
  have e2 := exec_pushNone p hp .M ⟨cx, [none], t.map some ++ [none], M⟩ h hc
  obtain ⟨m3, hm3, e3⟩ := split_exec p hp t cx [none] (none :: M) h hc ht
  have e4 := exec_pushNone p hp .B ⟨{ cx with cur := none },
      (t.filter (fun x => !keyBit cx.j x)).reverse.map some ++ [none], [],
      (t.filter (fun x => keyBit cx.j x)).reverse.map some ++ none :: M⟩ h0 hc0
  have hs1 : Small p (t.filter (fun x => keyBit cx.j x)).reverse :=
    fun x hx => ht x (List.mem_of_mem_filter (List.mem_reverse.1 hx))
  have hs0 : Small p (t.filter (fun x => !keyBit cx.j x)).reverse :=
    fun x hx => ht x (List.mem_of_mem_filter (List.mem_reverse.1 hx))
  obtain ⟨m5, hm5, e5⟩ := move_exec_M p hp (t.filter (fun x => keyBit cx.j x)).reverse { cx with cur := none }
    ((t.filter (fun x => !keyBit cx.j x)).reverse.map some ++ [none]) [none] M h0 hc0 hs1
  obtain ⟨m6, hm6, e6⟩ := move_exec_A p hp (t.filter (fun x => !keyBit cx.j x)).reverse { cx with cur := none }
    ((t.filter (fun x => keyBit cx.j x)).reverse.reverse.map some ++ [none]) M [] h0 hc0 hs0
  have hl1 : (t.filter (fun x => keyBit cx.j x)).length ≤ t.length := List.length_filter_le _ _
  have hl0 : (t.filter (fun x => !keyBit cx.j x)).length ≤ t.length := List.length_filter_le _ _
  simp only [List.length_reverse] at hm5 hm6
  have hsum : (t.filter (fun x => !keyBit cx.j x)).length + (t.filter (fun x => keyBit cx.j x)).length
      = t.length := by
    have := (rpass_perm cx.j t).length_eq; simpa [rpass] using this
  refine ⟨1 + (1 + (m3 + (1 + (m5 + m6)))), by nlinarith, ?_⟩
  refine Exec.seq e1 (Exec.seq (exec_congr e2 (by rfl)) (Exec.seq (exec_congr e3 (by rfl))
    (Exec.seq (exec_congr e4 (by rfl)) (Exec.seq (exec_congr e5 (by rfl)) (exec_congr e6 ?_)))))
  simp [rpass]
theorem radixLoop_exec : ∀ (J : ℕ) (t : List SR) (cx : Ctx) (M : List W), Bd p cx → CurOK p cx →
    Small p t → cx.j = J →
    ∃ m ≤ J * (9 * t.length + 18) + 1,
      Exec p.R (.loop tJ pt_tJ (.seq (.upd fDecJ pt_fDecJ) pass)) ⟨cx, [], t.map some ++ [none], M⟩ m
        ⟨{ cx with cur := if J = 0 then cx.cur else none, j := 0 }, [], (rsort J t).map some ++ [none], M⟩ := by
  intro J
  induction J with
  | zero =>
    intro t cx M h hc ht hj
    refine ⟨1, by simp, exec_congr (Exec.loopF (lenR p hp cx h hc) (by simp [tJ, hj])) ?_⟩
    cases cx; simp_all [rsort]
  | succ J ih =>
    intro t cx M h hc ht hj
    have e1 : Exec p.R (Prog.upd (W := W) fDecJ pt_fDecJ) ⟨cx, [], t.map some ++ [none], M⟩ 1
        ⟨{ cx with j := J }, [], t.map some ++ [none], M⟩ :=
      exec_congr (Exec.upd (lenR p hp cx h hc)) (by simp [fDecJ, hj])
    have h1 : Bd p { cx with j := J } := { h with j := (by have := h.j; rw [hj] at this; show J ≤ 4 * p.Bs; omega) }
    obtain ⟨m2, hm2, e2⟩ := pass_exec p hp t { cx with j := J } M h1 hc ht
    have hperm := rpass_perm J t
    have ht' : Small p (rpass J t) := fun x hx => ht x (hperm.subset hx)
    obtain ⟨m3, hm3, e3⟩ := ih (rpass J t) { cx with j := J, cur := none } M
      (Bd_cur p (c := { cx with j := J }) none h1) (CurOK_none p { cx with j := J }) ht' rfl
    rw [hperm.length_eq] at hm3
    refine ⟨1 + m2 + 1 + m3, by nlinarith, exec_congr (Exec.loopT (lenR p hp cx h hc)
      (by simp [tJ, hj]) (Exec.seq e1 e2) e3) ?_⟩
    simp [rsort]
theorem radix_exec (t : List SR) (cx : Ctx) (M : List W) (h : Bd p cx) (hc : CurOK p cx)
    (ht : Small p t) :
    ∃ m ≤ cx.P * (9 * t.length + 18) + 2,
      Exec p.R radix ⟨cx, [], t.map some ++ [none], M⟩ m
        ⟨{ cx with cur := if cx.P = 0 then cx.cur else none, j := 0 }, [], (rsort cx.P t).map some ++ [none], M⟩ := by
  have e1 : Exec p.R (Prog.upd (W := W) fSetJ pt_fSetJ) ⟨cx, [], t.map some ++ [none], M⟩ 1
      ⟨{ cx with j := cx.P }, [], t.map some ++ [none], M⟩ := Exec.upd (lenR p hp cx h hc)
  have h1 : Bd p { cx with j := cx.P } := { h with j := h.P }
  obtain ⟨m, hm, e2⟩ := radixLoop_exec p hp cx.P t { cx with j := cx.P } M h1 hc ht rfl
  exact ⟨1 + m, by omega, exec_congr (Exec.seq e1 e2) (by simp)⟩
theorem dedup_exec (t : List SR) (cx : Ctx) (M : List W) (h : Bd p cx) (hc : CurOK p cx)
    (ht : Small p t) :
    ∃ m ≤ 5 * t.length + 7, Exec p.R dedup ⟨cx, [], t.map some ++ [none], M⟩ m
      ⟨{ cx with cur := none, last := ddLast none t }, (dedupAdj t).reverse.map some ++ [none], [], M⟩ := by
  have e1 := exec_pushNone p hp .A ⟨cx, [], t.map some ++ [none], M⟩ h hc
  have h2 : Bd p { cx with last := none } := { h with last := by intro x hx; cases hx }
  have e2 : Exec p.R (Prog.upd (W := W) fResetLast pt_fResetLast) ⟨cx, [none], t.map some ++ [none], M⟩ 1
      ⟨{ cx with last := none }, [none], t.map some ++ [none], M⟩ := Exec.upd (lenR p hp cx h hc)
  let Φ : Cf → Prop := fun c => Bd p c.ctx ∧ ∀ x, c.ctx.last = some x → x ∈ t
  obtain ⟨m, hm, hex⟩ := foreach_exec (R := p.R) (B := 2) .B dedupBody fDd Φ [] t
    (fun c x hx hΦ hcur => by
      obtain ⟨cx', A', B', M'⟩ := c
      simp only at hcur hΦ
      have hc' : CurOK p cx' := by intro y hy; rw [hcur] at hy; cases hy; exact ht x hx
      by_cases hk : cx'.last = some x
      · refine ⟨1 + 1, le_refl _, exec_congr (Exec.iteT (lenR p hp _ hΦ.1 hc')
          (by rw [tSame_eq _ _ hcur]; simp [hk]) (Exec.upd (lenR p hp _ hΦ.1 hc'))) ?_⟩
        simp [fDd, hk, fId]
      · refine ⟨1 + 1, le_refl _, exec_congr (Exec.iteF (lenR p hp _ hΦ.1 hc')
          (by rw [tSame_eq _ _ hcur]; simp [hk]) (Exec.push (lenR p hp _ hΦ.1 hc'))) ?_⟩
        simp [fDd, hk, hDedup, hcur, Cfg.set, Cfg.get])
    (fun c x _ _ _ => by unfold fDd; split <;> rfl)
    (fun c x _ _ _ => by unfold fDd; split <;> rfl)
    (fun c x hx hΦ _ => by
      unfold fDd; split
      · exact hΦ
      · refine ⟨{ hΦ.1 with last := ?_ }, ?_⟩
        · intro y hy; simp at hy; subst hy; exact ht _ hx
        · intro y hy; simp at hy; subst hy; exact hx)
    (fun c l w hΦ => ⟨Bd_cur p _ hΦ.1, hΦ.2⟩)
    (fun c hΦ hcur => lenR p hp _ hΦ.1 (by
      rcases hcur with h0 | ⟨x, hx, h0⟩
      · intro y hy; rw [h0] at hy; cases hy
      · intro y hy; rw [h0] at hy; cases hy; exact ht x hx))
    (fun x hx => hp.some x (ht x hx)) hp.none ⟨{ cx with last := none }, [none], t.map some ++ [none], M⟩
    ⟨h2, by intro x hx; cases hx⟩ (lenR p hp _ h2 hc) rfl
  refine ⟨1 + (1 + m), by nlinarith, Exec.seq (exec_congr e1 rfl) (Exec.seq e2 (exec_congr hex ?_))⟩
  rw [feRun_dd]; simp [ddf_none]
end
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM CutRankSched
theorem ddLast_mem : ∀ (o : Option SR) (t : List SR) (x : SR), ddLast o t = some x → o = some x ∨ x ∈ t := by
  intro o t
  induction t generalizing o with
  | nil => intro x h; exact Or.inl h
  | cons y t ih =>
    intro x h
    simp only [ddLast] at h
    split at h
    · rcases ih o x h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [h1])
    · rcases ih (some y) x h with h1 | h1
      · cases h1; exact Or.inr (by simp)
      · exact Or.inr (by simp [h1])
theorem keyLen_le (s : List SR) (P : ℕ) (h : ∀ x ∈ s, (ser x).length ≤ P) : keyLen s ≤ P := by
  induction s with
  | nil => simp [keyLen]
  | cons y s ih =>
    simp only [keyLen, List.map_cons, List.foldr_cons] at *
    exact max_le (h y (by simp)) (ih (fun x hx => h x (by simp [hx])))
theorem flatMap_length_le (d : Dat) (k : ℕ) (l : List SR) :
    (l.flatMap (succR d k)).length ≤ l.length * (d.n + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := succR_length d k x
    nlinarith
section
variable (p : Prm) (hp : PrmOK p)
include hp
theorem layer_exec (l : List SR) (cx : Ctx) (Mst : List W) (h : Bd p cx) (hc : CurOK p cx)
    (hbuf : cx.buf = []) (hn : cx.d.n ≤ p.n) (hk : cx.k < p.n)
    (hl : Small p l) (hs : Small p (l.flatMap (succR cx.d cx.k))) :
    ∃ m ≤ 100 * (l.length + 1) * (p.n + 2) * (p.Bs + 1), ∃ cx' : Ctx,
      cx'.d = cx.d ∧ cx'.k = cx.k + 1 ∧ cx'.buf = [] ∧ Bd p cx' ∧ CurOK p cx' ∧
      Exec p.R layer ⟨cx, l.map some ++ [none], [], Mst⟩ m
        ⟨cx', (dedupAdj (rsort (pmax 0 (l.flatMap (succR cx.d cx.k)))
            (l.flatMap (succR cx.d cx.k)).reverse)).reverse.map some ++ [none], [],
          l.reverse.map some ++ none :: Mst⟩ := by
  set F := l.flatMap (succR cx.d cx.k) with hF
  set Pv := pmax 0 F with hPv
  have e1 := exec_pushNone p hp .M ⟨cx, l.map some ++ [none], [], Mst⟩ h hc
  have e2 := exec_pushNone p hp .B ⟨cx, l.map some ++ [none], [], none :: Mst⟩ h hc
  have h3 : Bd p { cx with P := 0 } := { h with P := Nat.zero_le _ }
  have e3 : Exec p.R (Prog.upd (W := W) fResetP pt_fResetP) ⟨cx, l.map some ++ [none], [none], none :: Mst⟩ 1
      ⟨{ cx with P := 0 }, l.map some ++ [none], [none], none :: Mst⟩ := Exec.upd (lenR p hp cx h hc)
  obtain ⟨m4, hm4, e4⟩ := expand_exec p hp l { cx with P := 0 } [none] (none :: Mst) h3 hc hbuf hn hl
    (fun x hx y hy => hs y (List.mem_flatMap.2 ⟨x, hx, hy⟩))
  have hPv4 : Pv ≤ 4 * p.Bs := pmax_le _ _ _ (Nat.zero_le _)
    (fun y hy => le_trans (ser_length_le y) (by have := hs y hy; omega))
  set cx4 : Ctx := { cx with cur := none, P := Pv } with hcx4
  have h4 : Bd p cx4 := { h with P := hPv4 }
  have hc4 : CurOK p cx4 := by intro y hy; cases hy
  have ht : Small p F.reverse := fun x hx => hs x (List.mem_reverse.1 hx)
  obtain ⟨m5, hm5, e5⟩ := radix_exec p hp F.reverse cx4 (l.reverse.map some ++ none :: Mst) h4 hc4 ht
  set cx5 : Ctx := { cx4 with cur := if cx4.P = 0 then cx4.cur else none, j := 0 } with hcx5
  have h5 : Bd p cx5 := { h4 with j := Nat.zero_le _ }
  have hc5 : CurOK p cx5 := by intro y hy; simp [hcx5, hcx4] at hy
  have ht5 : Small p (rsort cx4.P F.reverse) := fun x hx => ht x ((rsort_perm _ _).subset hx)
  obtain ⟨m6, hm6, e6⟩ := dedup_exec p hp (rsort cx4.P F.reverse) cx5 (l.reverse.map some ++ none :: Mst)
    h5 hc5 ht5
  set cx6 : Ctx := { cx5 with cur := none, last := ddLast none (rsort cx4.P F.reverse) } with hcx6
  have h6last : ∀ x, cx6.last = some x → len x ≤ p.Bs := by
    intro x hx
    rcases ddLast_mem none _ x hx with h0 | h0
    · cases h0
    · exact ht5 x h0
  have h6 : Bd p cx6 := { h5 with last := h6last }
  have hc6 : CurOK p cx6 := by intro y hy; cases hy
  have e7 : Exec p.R (Prog.upd (W := W) fIncK pt_fIncK) ⟨cx6, (dedupAdj (rsort cx4.P F.reverse)).reverse.map some
      ++ [none], [], l.reverse.map some ++ none :: Mst⟩ 1 ⟨{ cx6 with k := cx6.k + 1 },
      (dedupAdj (rsort cx4.P F.reverse)).reverse.map some ++ [none], [], l.reverse.map some ++ none :: Mst⟩ :=
    Exec.upd (lenR p hp cx6 h6 hc6)
  have hT : F.reverse.length ≤ l.length * (p.n + 1) := by
    rw [List.length_reverse]
    exact le_trans (flatMap_length_le _ _ _) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨1 + (1 + (1 + (m4 + (m5 + (m6 + 1))))), ?_, { cx6 with k := cx6.k + 1 }, rfl, rfl, hbuf,
    { h6 with k := by show cx.k + 1 ≤ p.n; omega }, hc6, ?_⟩
  · have hP : cx4.P ≤ 4 * p.Bs := hPv4
    have a1 : m5 ≤ 4 * p.Bs * (9 * (l.length * (p.n + 1)) + 18) + 2 :=
      le_trans hm5 (by have := Nat.mul_le_mul hP (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hT) 18); omega)
    have a2 : m6 ≤ 5 * (l.length * (p.n + 1)) + 7 := by
      have := rsort_perm cx4.P F.reverse
      rw [this.length_eq] at hm6; omega
    have a0 : m4 ≤ (l.length + 1) * (2 * p.n + 9) := hm4
    nlinarith [Nat.zero_le (l.length * p.n), Nat.zero_le (p.Bs * l.length), Nat.zero_le (p.Bs * p.n),
      Nat.zero_le (p.Bs * l.length * p.n)]
  · refine Exec.seq (exec_congr e1 rfl) (Exec.seq (exec_congr e2 rfl) (Exec.seq e3 (Exec.seq
      (exec_congr e4 ?_) (Exec.seq (exec_congr e5 ?_) (Exec.seq (exec_congr e6 rfl) e7)))))
    all_goals first | rfl | (simp [hcx4, List.map_reverse]; done) | (simp [hcx4, List.map_reverse]; rfl)
end
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM CutRankSched
def stor (Ls : ℕ → List SR) : ℕ → List W
  | 0 => []
  | i + 1 => (Ls i).reverse.map some ++ none :: stor Ls i
theorem stor_congr (Ls Ls' : ℕ → List SR) : ∀ k, (∀ i < k, Ls i = Ls' i) → stor Ls k = stor Ls' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [stor]
    rw [h k (by omega), ih (fun i hi => h i (by omega))]
noncomputable def BsOf (I : Instance) (L : ℕ) : ℕ := 64 * (L + 1) * (I.n + 1) ^ 2 * 2 ^ cutRank I
section
variable {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (hL : 1 ≤ L)
variable (p : Prm) (hp : PrmOK p) (hpn : p.n = I.n) (hpB : p.Bs = BsOf I L)
include hd hL hp hpn hpB
theorem small_of_layer (k : ℕ) (hk : k ≤ I.n) (l : List SR) (hl : LayerOK I L k l) : Small p l := by
  intro x hx; rw [hpB]; exact layerOK_len hL k hk l hl x hx
theorem small_succ (k : ℕ) (hk : k < I.n) (l : List SR) (hl : LayerOK I L k l) :
    Small p (l.flatMap (succR d k)) := by
  have h' := layerOK_succ hd hL k hk l hl (l.flatMap (succR d k)) (List.Perm.refl _)
    (l.flatMap (succR d k)).dedup ⟨List.nodup_dedup _, fun x => List.mem_dedup⟩
  intro y hy
  exact small_of_layer hd hL p hp hpn hpB (k + 1) (by omega) _ h' y (List.mem_dedup.2 hy)
theorem layers_exec : ∀ (j k : ℕ), j + k = I.n → ∀ (cx : Ctx) (l : List SR) (Ls : ℕ → List SR),
    cx.d = d → cx.k = k → cx.buf = [] → Bd p cx → CurOK p cx → LayerOK I L k l →
    (∀ i < k, LayerOK I L i (Ls i)) →
    ∃ m ≤ j * (100 * (Sb I L + 1) * (p.n + 2) * (p.Bs + 1) + 1) + 1, ∃ (cx' : Ctx) (lN : List SR)
      (Ls' : ℕ → List SR), cx'.d = d ∧ cx'.k = I.n ∧ cx'.buf = [] ∧ Bd p cx' ∧ CurOK p cx' ∧
      LayerOK I L I.n lN ∧ (∀ i < I.n, LayerOK I L i (Ls' i)) ∧
      Exec p.R layers ⟨cx, l.map some ++ [none], [], stor Ls k⟩ m ⟨cx', lN.map some ++ [none], [], stor Ls' I.n⟩ := by
  have hdn : d.n = I.n := hd.1
  intro j
  induction j with
  | zero =>
    intro k hjk cx l Ls hcd hck hbuf h hc hl hLs
    have hk : k = I.n := by omega
    subst hk
    refine ⟨1, by simp, cx, l, Ls, hcd, hck, hbuf, h, hc, hl, hLs, ?_⟩
    exact Exec.loopF (lenR p hp cx h hc) (by simp [tK, hcd, hck, hdn])
  | succ j ih =>
    intro k hjk cx l Ls hcd hck hbuf h hc hl hLs
    have hk : k < I.n := by omega
    have hsl := small_of_layer hd hL p hp hpn hpB k hk.le l hl
    have hss := small_succ hd hL p hp hpn hpB k hk l hl
    rw [← hcd, ← hck] at hss
    obtain ⟨m1, hm1, cx1, h1d, h1k, h1buf, h1, hc1, e1⟩ := layer_exec p hp l cx (stor Ls k) h hc hbuf
      (by rw [hcd, hdn, hpn]) (by rw [hck, hpn]; exact hk) hsl hss
    rw [hcd, hck] at e1
    set F := l.flatMap (succR d k) with hF
    set l' := (dedupAdj (rsort (pmax 0 F) F.reverse)).reverse with hl'
    have hkey : keyLen F.reverse ≤ pmax 0 F :=
      keyLen_le _ _ (fun x hx => (le_pmax 0 F).2 x (List.mem_reverse.1 hx))
    have hspec := rsort_dedup_spec F.reverse (pmax 0 F) hkey
    have hlok' : LayerOK I L (k + 1) l' := layerOK_succ hd hL k hk l hl F.reverse (List.reverse_perm F) l'
      ⟨List.nodup_reverse.2 hspec.1, fun x => by rw [hl', List.mem_reverse]; exact hspec.2 x⟩
    set Ls' : ℕ → List SR := fun i => if i = k then l else Ls i with hLs'
    have hstor : l.reverse.map some ++ none :: stor Ls k = stor Ls' (k + 1) := by
      simp only [stor, hLs', if_pos rfl]
      congr 2
      exact stor_congr _ _ k (fun i hi => by simp [Nat.ne_of_lt hi])
    have hLs'ok : ∀ i < k + 1, LayerOK I L i (Ls' i) := by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp [hLs', hl]
      · simp only [hLs', hik, if_false]; exact hLs i (by omega)
    obtain ⟨m2, hm2, cx2, lN, Ls2, h2d, h2k, h2buf, h2, hc2, hlN, hLs2, e2⟩ :=
      ih (k + 1) (by omega) cx1 l' Ls' (by rw [h1d, hcd]) (by rw [h1k, hck]) h1buf h1 hc1 hlok' hLs'ok
    have hlen : l.length ≤ Sb I L := layerOK_length hL k hk.le l hl
    refine ⟨m1 + 1 + m2, ?_, cx2, lN, Ls2, h2d, h2k, h2buf, h2, hc2, hlN, hLs2, ?_⟩
    · have : m1 ≤ 100 * (Sb I L + 1) * (p.n + 2) * (p.Bs + 1) := le_trans hm1 (by
        have := Nat.mul_le_mul_right (p.Bs + 1) (Nat.mul_le_mul_right (p.n + 2)
          (Nat.mul_le_mul_left 100 (Nat.add_le_add_right hlen 1)))
        simpa [Nat.mul_assoc] using this)
      rw [Nat.succ_mul]; omega
    · refine Exec.loopT (lenR p hp cx h hc) (by simp [tK, hcd, hck, hdn, hk]) e1 ?_
      rw [hstor]; exact e2
end
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM CutRankSched
def fScan (c : Cf) (x : SR) : Cf :=
  if (!c.ctx.done && !(stepsTo c.ctx.d c.ctx.k x c.ctx.tgt).isEmpty) = true then
    ⟨{ c.ctx with lam := (stepsTo c.ctx.d c.ctx.k x c.ctx.tgt).headD 0 :: c.ctx.lam, tgt := x, done := true }, c.A, c.B, c.M⟩
  else c
def scanQ (cx : Ctx) (x : SR) : Bool := !(stepsTo cx.d cx.k x cx.tgt).isEmpty
theorem feRun_scan_done : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W), cx.done = true →
    feRun .M fScan rest ⟨cx, A, B, M⟩ t = ⟨{ cx with cur := none }, A, B, rest⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest _; rfl
  | cons x t ih =>
    intro cx A B M rest hd
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .M (t.map some ++ none :: rest) (some x) =
      ⟨{ cx with cur := some x }, A, B, t.map some ++ none :: rest⟩ from rfl]
    have hf : fScan ⟨{ cx with cur := some x }, A, B, t.map some ++ none :: rest⟩ x =
        ⟨{ cx with cur := some x }, A, B, t.map some ++ none :: rest⟩ := by simp [fScan, hd]
    rw [hf, ih { cx with cur := some x } _ _ _ _ hd]
theorem feRun_scan_none : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W), cx.done = false →
    t.find? (scanQ cx) = none →
    feRun .M fScan rest ⟨cx, A, B, M⟩ t = ⟨{ cx with cur := none }, A, B, rest⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest _ _; rfl
  | cons x t ih =>
    intro cx A B M rest hd hf
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf
    · rename_i hq
      simp only [feRun]
      rw [show setCur ⟨cx, A, B, M⟩ .M (t.map some ++ none :: rest) (some x) =
        ⟨{ cx with cur := some x }, A, B, t.map some ++ none :: rest⟩ from rfl]
      have : (!cx.done && !(stepsTo cx.d cx.k x cx.tgt).isEmpty) = false := by
        simp only [scanQ] at hq; simp [hd]; simpa using hq
      simp only [fScan, this, Bool.false_eq_true, ↓reduceIte]
      rw [ih { cx with cur := some x } _ _ _ _ hd hf]
theorem feRun_scan_some : ∀ (t : List SR) (cx : Ctx) (A B M rest : List W) (x : SR), cx.done = false →
    t.find? (scanQ cx) = some x →
    feRun .M fScan rest ⟨cx, A, B, M⟩ t =
      ⟨{ cx with cur := none, lam := (stepsTo cx.d cx.k x cx.tgt).headD 0 :: cx.lam, tgt := x, done := true },
        A, B, rest⟩ := by
  intro t
  induction t with
  | nil => intro cx A B M rest x _ hf; cases hf
  | cons y t ih =>
    intro cx A B M rest x hd hf
    simp only [List.find?_cons] at hf
    simp only [feRun]
    rw [show setCur ⟨cx, A, B, M⟩ .M (t.map some ++ none :: rest) (some y) =
      ⟨{ cx with cur := some y }, A, B, t.map some ++ none :: rest⟩ from rfl]
    split at hf
    · rename_i hq
      cases hf
      have : (!cx.done && !(stepsTo cx.d cx.k y cx.tgt).isEmpty) = true := by
        simp only [scanQ] at hq; simp [hd]; simpa using hq
      simp only [fScan, this, ↓reduceIte]
      rw [feRun_scan_done _ _ _ _ _ _ rfl]
    · rename_i hq
      have : (!cx.done && !(stepsTo cx.d cx.k y cx.tgt).isEmpty) = false := by
        simp only [scanQ] at hq; simp [hd]; simpa using hq
      simp only [fScan, this, Bool.false_eq_true, ↓reduceIte]
      rw [ih { cx with cur := some y } _ _ _ _ _ hd hf]
def Chain (d : Dat) (n k : ℕ) (lam : List ℕ) (tgt : SR) : Prop :=
  lam.length = n - k ∧ ∃ xs : ℕ → SR, xs k = tgt ∧ ∀ i, k ≤ i → i < n →
    lam.getD (i - k) 0 < d.Lc ∧ legalR d i (xs i) (lam.getD (i - k) 0) = true ∧
      nextR d i (xs i) (lam.getD (i - k) 0) = xs (i + 1)
theorem chain_start (d : Dat) (n : ℕ) (tgt : SR) : Chain d n n [] tgt :=
  ⟨by simp, fun _ => tgt, rfl, fun i h1 h2 => by omega⟩
theorem chain_step (d : Dat) (n k : ℕ) (hk : k < n) (lam : List ℕ) (tgt x : SR) (t0 : ℕ)
    (h : Chain d n (k + 1) lam tgt) (ht : t0 < d.Lc ∧ legalR d k x t0 = true ∧ nextR d k x t0 = tgt) :
    Chain d n k (t0 :: lam) x := by
  obtain ⟨hlen, xs, hxs, hch⟩ := h
  refine ⟨by simp [hlen]; omega, fun i => if i = k then x else xs i, by simp, ?_⟩
  intro i hi1 hi2
  by_cases hik : i = k
  · subst hik
    simp only [Nat.sub_self, List.getD_cons_zero, if_true, show ¬ (i + 1 = i) by omega, if_false, hxs]
    exact ht
  · have hi : k + 1 ≤ i := by omega
    have e : i - k = (i - (k + 1)) + 1 := by omega
    simp only [hik, if_false, show ¬ (i + 1 = k) by omega, e, List.getD_cons_succ]
    exact hch i hi hi2
section
variable {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (hL : 1 ≤ L)
variable (p : Prm) (hp : PrmOK p) (hpn : p.n = I.n) (hpB : p.Bs = BsOf I L)
include hd hL hp hpn hpB
theorem scan_exec (k : ℕ) (hk : k < I.n) (t : List SR) (ht : Small p t) (cx : Ctx) (A B rest : List W)
    (hcd : cx.d = d) (hck : cx.k = k) (hdone : cx.done = false) (hlam : cx.lam.length + 1 ≤ p.n)
    (h : Bd p cx) (hc : CurOK p cx) :
    ∃ m ≤ (t.length + 1) * 5, Exec p.R (foreach .M scanBody) ⟨cx, A, B, t.map some ++ none :: rest⟩ m
      (feRun .M fScan rest ⟨cx, A, B, t.map some ++ none :: rest⟩ t) := by
  have hdn : d.n = I.n := hd.1
  let Φ : Cf → Prop := fun c => Bd p c.ctx ∧ c.ctx.d = d ∧ c.ctx.k = k ∧
    (c.ctx.done = false → c.ctx.lam.length + 1 ≤ p.n)
  obtain ⟨m, hm, hex⟩ := foreach_exec (R := p.R) (B := 2) .M scanBody fScan Φ rest t
    (fun c x hx hΦ hcur => by
      obtain ⟨cx', A', B', M'⟩ := c
      simp only at hcur hΦ
      have hc' : CurOK p cx' := by intro y hy; rw [hcur] at hy; cases hy; exact ht x hx
      by_cases hq : (!cx'.done && !(stepsTo cx'.d cx'.k x cx'.tgt).isEmpty) = true
      · refine ⟨1 + 1, le_refl _, exec_congr (Exec.iteT (lenR p hp _ hΦ.1 hc')
          (by simpa [tFound, hcur, e0] using hq) (Exec.upd (lenR p hp _ hΦ.1 hc'))) ?_⟩
        simp only [fScan, hq, if_true]; simp [fFound, hcur]
      · refine ⟨1 + 1, le_refl _, exec_congr (Exec.iteF (lenR p hp _ hΦ.1 hc')
          (by simpa [tFound, hcur, e0] using hq) (Exec.upd (lenR p hp _ hΦ.1 hc'))) ?_⟩
        simp only [fScan, hq]; simp [fId])
    (fun c x _ _ _ => by unfold fScan; split <;> rfl)
    (fun c x _ _ _ => by unfold fScan; split <;> rfl)
    (fun c x hx hΦ hcur => by
      obtain ⟨hB, hd', hk', hl'⟩ := hΦ
      unfold fScan; split
      · rename_i hq
        have hdn' : c.ctx.done = false := by simp at hq; exact hq.1
        have hne : stepsTo c.ctx.d c.ctx.k x c.ctx.tgt ≠ [] := by
          simp at hq; exact hq.2
        have hmem : (stepsTo c.ctx.d c.ctx.k x c.ctx.tgt).headD 0 ∈ stepsTo c.ctx.d c.ctx.k x c.ctx.tgt := by
          cases hst : stepsTo c.ctx.d c.ctx.k x c.ctx.tgt with
          | nil => exact absurd hst hne
          | cons a l => simp
        have h3 := ((mem_stepsTo (d := c.ctx.d) _ _ _ _).1 hmem).1
        have hLc : c.ctx.d.Lc ≤ p.n + 1 := by
          rw [hd', hpn, ← hdn]; exact min_le_right _ _
        refine ⟨{ hB with
          laml := (by have := hl' hdn'; show c.ctx.lam.length + 1 ≤ p.n; omega)
          lam := (by
            intro t' ht'
            rcases List.mem_cons.1 ht' with rfl | ht'
            · omega
            · exact hB.lam t' ht')
          tgt := ht x hx }, hd', hk', fun h0 => by simp at h0⟩
      · exact ⟨hB, hd', hk', hl'⟩)
    (fun c l w hΦ => ⟨Bd_cur p _ hΦ.1, hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2⟩)
    (fun c hΦ hcur => lenR p hp _ hΦ.1 (by
      rcases hcur with h0 | ⟨x, hx, h0⟩
      · intro y hy; rw [h0] at hy; cases hy
      · intro y hy; rw [h0] at hy; cases hy; exact ht x hx))
    (fun x hx => hp.some x (ht x hx)) hp.none ⟨cx, A, B, t.map some ++ none :: rest⟩
    ⟨h, hcd, hck, fun _ => hlam⟩ (lenR p hp cx h hc) rfl
  exact ⟨m, hm, hex⟩
theorem bt_exec (LL : ℕ → List SR) (hLL : ∀ i ≤ I.n, LayerOK I L i (LL i)) :
    ∀ (k : ℕ) (cx : Ctx) (A B : List W), k ≤ I.n → cx.d = d → cx.k = k → Bd p cx → CurOK p cx →
      cx.tgt ∈ LL k → Chain d I.n k cx.lam cx.tgt →
      ∃ m ≤ k * (5 * (Sb I L + 1) + 2) + 1, ∃ cx' : Ctx, cx'.d = d ∧ Bd p cx' ∧ CurOK p cx' ∧
        cx'.res = cx.res ∧ Chain d I.n 0 cx'.lam cx'.tgt ∧ cx'.tgt ∈ LL 0 ∧
        Exec p.R (.loop tKpos pt_tKpos btIter) ⟨cx, A, B, stor LL k⟩ m ⟨cx', A, B, []⟩ := by
  have hdn : d.n = I.n := hd.1
  intro k
  induction k with
  | zero =>
    intro cx A B _ hcd hck h hc htgt hch
    refine ⟨1, by simp, cx, hcd, h, hc, rfl, hch, htgt, ?_⟩
    exact Exec.loopF (lenR p hp cx h hc) (by simp [tKpos, hck])
  | succ k ih =>
    intro cx A B hk hcd hck h hc htgt hch
    set cx1 : Ctx := { cx with k := k, done := false } with hcx1
    have h1 : Bd p cx1 := { h with k := by show k ≤ p.n; omega }
    have e1 : Exec p.R (Prog.upd (W := W) fDecK pt_fDecK) ⟨cx, A, B, stor LL (k + 1)⟩ 1
        ⟨cx1, A, B, stor LL (k + 1)⟩ := exec_congr (Exec.upd (lenR p hp cx h hc)) (by simp [fDecK, hck, hcx1])
    have hlk := hLL k (by omega)
    have hsm : Small p (LL k).reverse := fun x hx =>
      small_of_layer hd hL p hp hpn hpB k (by omega) (LL k) hlk x (List.mem_reverse.1 hx)
    have hlam1 : cx1.lam.length + 1 ≤ p.n := by
      have := hch.1; simp [hcx1]; rw [this, hpn]; omega
    obtain ⟨m2, hm2, e2⟩ := scan_exec hd hL p hp hpn hpB k (by omega) (LL k).reverse hsm cx1 A B
      (stor LL k) (by simp [hcx1, hcd]) rfl rfl hlam1 h1 hc
    obtain ⟨x0, hx0, hne⟩ := exists_pred hd k (by omega) (LL k) (LL (k + 1)) hlk (hLL (k + 1) hk) cx.tgt htgt
    have hfind : ∃ x, (LL k).reverse.find? (scanQ cx1) = some x := by
      cases hf : (LL k).reverse.find? (scanQ cx1) with
      | some x => exact ⟨x, rfl⟩
      | none =>
        exfalso
        have := List.find?_eq_none.1 hf x0 (List.mem_reverse.2 hx0)
        simp [scanQ, hcx1, hcd] at this
        exact hne this
    obtain ⟨x, hfx⟩ := hfind
    have hxmem : x ∈ LL k := List.mem_reverse.1 (List.mem_of_find?_eq_some hfx)
    have hqx : scanQ cx1 x = true := List.find?_some hfx
    rw [show ((LL k).reverse.map some ++ none :: stor LL k) = stor LL (k + 1) from rfl] at e2
    rw [feRun_scan_some _ _ _ _ _ _ x rfl hfx] at e2
    set t0 := (stepsTo cx1.d cx1.k x cx1.tgt).headD 0 with ht0
    have hne' : stepsTo d k x cx.tgt ≠ [] := by
      simpa [scanQ, hcx1, hcd] using hqx
    have hmem : t0 ∈ stepsTo d k x cx.tgt := by
      rw [ht0]; simp only [hcx1, hcd]
      cases hst : stepsTo d k x cx.tgt with
      | nil => exact absurd hst hne'
      | cons a l => simp
    have hst := (mem_stepsTo (d := d) _ _ _ _).1 hmem
    set cx2 : Ctx := { cx1 with cur := none, lam := t0 :: cx1.lam, tgt := x, done := true } with hcx2
    have hLc : d.Lc ≤ p.n + 1 := by rw [hpn, ← hdn]; exact min_le_right _ _
    have h2 : Bd p cx2 := { h1 with
      laml := (by simp [hcx2]; omega)
      lam := (by
        intro t' ht'
        simp [hcx2] at ht'
        rcases ht' with rfl | ht'
        · omega
        · exact h1.lam t' ht')
      tgt := small_of_layer hd hL p hp hpn hpB k (by omega) (LL k) hlk x hxmem }
    have hch2 : Chain d I.n k cx2.lam cx2.tgt :=
      chain_step d I.n k (by omega) cx.lam cx.tgt x t0 hch hst
    obtain ⟨m3, hm3, cx3, h3d, h3, hc3, h3res, hch3, htgt3, e3⟩ :=
      ih cx2 A B (by omega) (by simp [hcx2, hcx1, hcd]) rfl h2 (by intro y hy; simp [hcx2] at hy) hxmem hch2
    have hlen : (LL k).length ≤ Sb I L := layerOK_length hL k (by omega) (LL k) hlk
    refine ⟨1 + m2 + 1 + m3, ?_, cx3, h3d, h3, hc3, by rw [h3res], hch3, htgt3, ?_⟩
    · simp only [List.length_reverse] at hm2
      have : m2 ≤ (Sb I L + 1) * 5 := le_trans hm2 (Nat.mul_le_mul_right 5 (by omega))
      rw [Nat.succ_mul]; nlinarith
    · exact Exec.loopT (lenR p hp cx h hc) (by simp [tKpos, hck]) (Exec.seq e1 e2) e3
theorem drain_exec (LL : ℕ → List SR) (hLL : ∀ i ≤ I.n, LayerOK I L i (LL i)) :
    ∀ (k : ℕ) (cx : Ctx) (A B : List W), k ≤ I.n → cx.k = k → Bd p cx → CurOK p cx →
      ∃ m ≤ k * (4 * (Sb I L + 1) + 2) + 1, ∃ cx' : Ctx, Bd p cx' ∧ CurOK p cx' ∧ cx'.res = cx.res ∧
        Exec p.R (.loop tKpos pt_tKpos (.seq (.upd fDecK pt_fDecK) (foreach .M skipP)))
          ⟨cx, A, B, stor LL k⟩ m ⟨cx', A, B, []⟩ := by
  intro k
  induction k with
  | zero =>
    intro cx A B _ hck h hc
    exact ⟨1, by simp, cx, h, hc, rfl, Exec.loopF (lenR p hp cx h hc) (by simp [tKpos, hck])⟩
  | succ k ih =>
    intro cx A B hk hck h hc
    set cx1 : Ctx := { cx with k := k, done := false } with hcx1
    have h1 : Bd p cx1 := { h with k := by show k ≤ p.n; omega }
    have e1 : Exec p.R (Prog.upd (W := W) fDecK pt_fDecK) ⟨cx, A, B, stor LL (k + 1)⟩ 1
        ⟨cx1, A, B, stor LL (k + 1)⟩ := exec_congr (Exec.upd (lenR p hp cx h hc)) (by simp [fDecK, hck, hcx1])
    have hlk := hLL k (by omega)
    have hsm : Small p (LL k).reverse := fun x hx =>
      small_of_layer hd hL p hp hpn hpB k (by omega) (LL k) hlk x (List.mem_reverse.1 hx)
    obtain ⟨m2, hm2, e2⟩ := foreach_exec (R := p.R) (B := 1) .M skipP fSkip (fun c => Bd p c.ctx)
      (stor LL k) (LL k).reverse
      (fun c x hx hΦ hcur => ⟨1, le_refl _, exec_congr (Exec.upd (lenR p hp _ hΦ (by
        intro y hy; rw [hcur] at hy; cases hy; exact hsm x hx))) (by cases c; rfl)⟩)
      (fun c x _ _ _ => rfl) (fun c x _ _ _ => rfl) (fun c x _ hΦ _ => hΦ)
      (fun c l w hΦ => Bd_cur p _ hΦ)
      (fun c hΦ hcur => lenR p hp _ hΦ (by
        rcases hcur with h0 | ⟨x, hx, h0⟩
        · intro y hy; rw [h0] at hy; cases hy
        · intro y hy; rw [h0] at hy; cases hy; exact hsm x hx))
      (fun x hx => hp.some x (hsm x hx)) hp.none ⟨cx1, A, B, stor LL (k + 1)⟩ h1 (lenR p hp cx1 h1 hc) rfl
    rw [feRun_skip] at e2
    obtain ⟨m3, hm3, cx3, h3, hc3, h3res, e3⟩ := ih { cx1 with cur := none } A B (by omega) rfl
      (Bd_cur p (c := cx1) none h1) (CurOK_none p cx1)
    have hlen : (LL k).length ≤ Sb I L := layerOK_length hL k (by omega) (LL k) hlk
    refine ⟨1 + m2 + 1 + m3, ?_, cx3, h3, hc3, by rw [h3res], ?_⟩
    · simp only [List.length_reverse] at hm2
      have : m2 ≤ (Sb I L + 1) * 4 := le_trans hm2 (Nat.mul_le_mul_right 4 (by omega))
      rw [Nat.succ_mul]; nlinarith
    · exact Exec.loopT (lenR p hp cx h hc) (by simp [tKpos, hck]) (Exec.seq e1 e2) e3
end
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM
theorem len_nat_le (k : ℕ) : len k ≤ 3 * k + 2 := by
  rw [len_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k)); omega
theorem len_list_le {α : Type} [Enc α] (B : ℕ) : ∀ l : List α, (∀ x ∈ l, len x ≤ B) →
    len l ≤ l.length * (B + 2) + 2 := by
  intro l
  induction l with
  | nil => intro _; simp [len_nil]
  | cons x l ih =>
    intro h
    rw [len_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons]; nlinarith
theorem len_opt_le (o : Option SR) (B : ℕ) (h : ∀ x, o = some x → len x ≤ B) : len o ≤ B + 4 := by
  cases o with
  | none => rw [len_none]; omega
  | some x => rw [len_some]; have := h x rfl; omega
theorem len_e0 : len e0 = 6 := rfl
def Rof (n Bs Rd Rres : ℕ) : ℕ :=
  Rd + (n + 1) * (Bs + 2) + 28 * Bs + n * (3 * n + 4) + 3 * n + 3 * Rres + 50
theorem len_ctx_le (p : Prm) (c : Ctx) (h : Bd p c) (hc : CurOK p c) :
    len c ≤ Rof p.n p.Bs p.Rd p.Rres := by
  rw [len_ctx]
  simp only [Ctx.toT, len_pair]
  have hk := len_nat_le c.k
  have hcur := len_opt_le c.cur p.Bs hc
  have hbuf := len_list_le p.Bs c.buf h.buf
  have hP := len_nat_le c.P
  have hj := len_nat_le c.j
  have hlast := len_opt_le c.last p.Bs h.last
  have hlam := len_list_le (3 * p.n + 2) c.lam (fun t ht => le_trans (len_nat_le t) (by have := h.lam t ht; omega))
  have hres := len_bools c.res
  have hdone := len_bool c.done
  have h1 := h.d; have h2 := h.k; have h3 := h.bufl; have h4 := h.P; have h5 := h.j
  have h6 := h.laml; have h7 := h.tgt; have h8 := h.res
  have a1 : c.buf.length * (p.Bs + 2) ≤ (p.n + 1) * (p.Bs + 2) := Nat.mul_le_mul_right _ h3
  have a2 : c.lam.length * (3 * p.n + 2 + 2) ≤ p.n * (3 * p.n + 4) := Nat.mul_le_mul h6 (le_refl _)
  unfold Rof; omega
theorem prmOK_of (n Bs Rd Rres : ℕ) : PrmOK ⟨n, Bs, Rd, Rres, Rof n Bs Rd Rres⟩ where
  ctx c h hc := len_ctx_le ⟨n, Bs, Rd, Rres, Rof n Bs Rd Rres⟩ c h hc
  some x hx := by rw [len_some]; simp only at hx ⊢; unfold Rof; nlinarith
  none := by rw [len_none]; show 2 ≤ Rof n Bs Rd Rres; unfold Rof; omega
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM CutRankSched OAI.Algorithms.SubexponentialSAT
theorem frame_length (w : List Bool) : (Encoding.frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [Encoding.frame, List.foldr_cons, List.length_cons] at *; omega
theorem countWord_length (t : ℕ) : (SqrtLogSpace.countWord t).length ≤ t + 1 := by
  unfold SqrtLogSpace.countWord
  split
  · simp
  · rw [Nat.size_eq_bits_len]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := t)); omega
theorem encSchedL_length (B : ℕ) : ∀ lam : List ℕ, (∀ t ∈ lam, t ≤ B) →
    (encSchedL lam).length ≤ lam.length * (2 * B + 5) + 1 := by
  intro lam
  induction lam with
  | nil => intro _; simp [encSchedL, Encoding.encodeList]
  | cons t lam ih =>
    intro h
    have h1 := ih (fun s hs => h s (by simp [hs]))
    have h2 := countWord_length t
    have h3 := h t (by simp)
    simp only [encSchedL, Encoding.encodeList, List.length_cons, List.length_append, frame_length] at h1 ⊢
    nlinarith
def RresOf (n : ℕ) : ℕ := n * (2 * n + 5) + 2
theorem res_len (n : ℕ) (lam : List ℕ) (h1 : lam.length ≤ n) (h2 : ∀ t ∈ lam, t ≤ n) :
    (true :: encSchedL lam).length ≤ RresOf n := by
  have := encSchedL_length n lam h2
  simp only [List.length_cons, RresOf]
  have : lam.length * (2 * n + 5) ≤ n * (2 * n + 5) := Nat.mul_le_mul_right _ h1
  omega
section
variable {I : Instance} {L : ℕ} {d : Dat} (hd : RepD I L d) (hL : 1 ≤ L)
variable (p : Prm) (hp : PrmOK p) (hpn : p.n = I.n) (hpB : p.Bs = BsOf I L) (hpR : p.Rres = RresOf I.n)
include hd hL hp hpn hpB hpR
theorem final_nil (LL : ℕ → List SR) (hLL : ∀ i ≤ I.n, LayerOK I L i (LL i)) (cx : Ctx)
    (hck : cx.k = I.n) (h : Bd p cx) (hc : CurOK p cx) :
    ∃ m ≤ 10 * (Sb I L + 1) * (I.n + 2), ∃ cx' : Ctx, Bd p cx' ∧ CurOK p cx' ∧
      Exec p.R final ⟨cx, [none], [], stor LL I.n⟩ m ⟨cx', [], [], []⟩ ∧ cx'.res = [false] := by
  have e1 : Exec p.R (popCur .A) ⟨cx, [none], [], stor LL I.n⟩ 1 ⟨{ cx with cur := none }, [], [], stor LL I.n⟩ :=
    exec_popCur (R := p.R) .A ⟨cx, [none], [], stor LL I.n⟩ none [] rfl (lenR p hp cx h hc) hp.none
  have h1 : Bd p { cx with cur := none } := Bd_cur p none h
  have hc1 : CurOK p { cx with cur := none } := CurOK_none p cx
  have h2res : ({ cx with cur := none, res := [false] } : Ctx).res.length ≤ p.Rres := by
    show 1 ≤ p.Rres; rw [hpR]; unfold RresOf; omega
  have h2 : Bd p { cx with cur := none, res := [false] } := { h1 with res := h2res }
  have e2 : Exec p.R (Prog.upd (W := W) fSetNo pt_fSetNo) ⟨{ cx with cur := none }, [], [], stor LL I.n⟩ 1
      ⟨{ cx with cur := none, res := [false] }, [], [], stor LL I.n⟩ := Exec.upd (lenR p hp _ h1 hc1)
  obtain ⟨m3, hm3, cx3, h3, hc3, h3res, e3⟩ := drain_exec hd hL p hp hpn hpB LL hLL I.n
    { cx with cur := none, res := [false] } [] [] le_rfl hck h2 (CurOK_none p cx)
  have e : Exec p.R final ⟨cx, [none], [], stor LL I.n⟩ (1 + (1 + m3 + 1)) ⟨cx3, [], [], []⟩ :=
    Exec.seq e1 (Exec.iteF (b := fun c : Ctx => c.cur.isSome) (hb := pt_isCur) (p := yesBr) (q := noBr)
      (lenR p hp _ h1 hc1) rfl (Exec.seq e2 e3))
  refine ⟨1 + (1 + m3 + 1), ?_, cx3, h3, hc3, e, h3res⟩
  have : m3 ≤ I.n * (4 * (Sb I L + 1) + 2) + 1 := hm3
  nlinarith
theorem skipA_exec (cx : Ctx) (h : Bd p cx) (hc : CurOK p cx) (l : List SR) (hs : Small p l)
    (M : List W) :
    ∃ m ≤ (l.length + 1) * 4, Exec p.R (foreach .A skipP) ⟨cx, l.map some ++ [none], [], M⟩ m
      ⟨{ cx with cur := none }, [], [], M⟩ := by
  obtain ⟨m3, hm3, e3⟩ := foreach_exec (R := p.R) (B := 1) .A skipP fSkip (fun c => Bd p c.ctx)
      [] l
      (fun c y hy hΦ hcur => ⟨1, le_refl _, exec_congr (Exec.upd (lenR p hp _ hΦ (by
        intro z hz; rw [hcur] at hz; cases hz; exact hs y hy))) (by cases c; rfl)⟩)
      (fun c y _ _ _ => rfl) (fun c y _ _ _ => rfl) (fun c y _ hΦ _ => hΦ)
      (fun c l w hΦ => Bd_cur p _ hΦ)
      (fun c hΦ hcur => lenR p hp _ hΦ (by
        rcases hcur with h0 | ⟨y, hy, h0⟩
        · intro z hz; rw [h0] at hz; cases hz
        · intro z hz; rw [h0] at hz; cases hz; exact hs y hy))
      (fun y hy => hp.some y (hs y hy)) hp.none ⟨cx, l.map some ++ [none], [], M⟩ h
      (lenR p hp cx h hc) rfl
  rw [feRun_skip] at e3
  exact ⟨m3, hm3, e3⟩
theorem final_cons (LL : ℕ → List SR) (hLL : ∀ i ≤ I.n, LayerOK I L i (LL i)) (cx : Ctx)
    (hcd : cx.d = d) (hck : cx.k = I.n) (h : Bd p cx) (hc : CurOK p cx) (x : SR) (l : List SR)
    (hx : x ∈ LL I.n) (hs : Small p (x :: l)) (hlen : (x :: l).length ≤ Sb I L) :
    ∃ m ≤ 10 * (Sb I L + 1) * (I.n + 2), ∃ cx' : Ctx, Bd p cx' ∧ CurOK p cx' ∧
      Exec p.R final ⟨cx, (x :: l).map some ++ [none], [], stor LL I.n⟩ m ⟨cx', [], [], []⟩ ∧
      ∃ lam, cx'.res = true :: encSchedL lam ∧ Chain d I.n 0 lam (initR d) := by
  have hxs : len x ≤ p.Bs := hs x (by simp)
  have hs' : Small p l := fun y hy => hs y (by simp [hy])
  have e1 : Exec p.R (popCur .A) ⟨cx, (x :: l).map some ++ [none], [], stor LL I.n⟩ 1
      ⟨{ cx with cur := some x }, l.map some ++ [none], [], stor LL I.n⟩ :=
    exec_popCur (R := p.R) .A ⟨cx, (x :: l).map some ++ [none], [], stor LL I.n⟩ (some x)
      (l.map some ++ [none]) rfl (lenR p hp cx h hc) (hp.some x hxs)
  have h1 : Bd p { cx with cur := some x } := Bd_cur p (some x) h
  have hc1 : CurOK p { cx with cur := some x } := CurOK_some p cx x hxs
  have h2l : ({ cx with cur := some x, tgt := x, lam := [] } : Ctx).lam.length ≤ p.n := by
    show 0 ≤ p.n; omega
  have h2l' : ∀ t ∈ ({ cx with cur := some x, tgt := x, lam := [] } : Ctx).lam, t ≤ p.n := by
    intro t ht; cases ht
  have h2 : Bd p { cx with cur := some x, tgt := x, lam := [] } :=
    { h1 with tgt := hxs, laml := h2l, lam := h2l' }
  have hc2 : CurOK p { cx with cur := some x, tgt := x, lam := [] } := CurOK_some p { cx with tgt := x, lam := [] } x hxs
  have e2 : Exec p.R (Prog.upd (W := W) fStartBT pt_fStartBT)
      ⟨{ cx with cur := some x }, l.map some ++ [none], [], stor LL I.n⟩ 1
      ⟨{ cx with cur := some x, tgt := x, lam := [] }, l.map some ++ [none], [], stor LL I.n⟩ :=
    Exec.upd (lenR p hp _ h1 hc1)
  obtain ⟨m3, hm3, e3⟩ := skipA_exec hd hL p hp hpn hpB hpR _ h2 hc2 l hs' (stor LL I.n)
  have h3 : Bd p { cx with cur := none, tgt := x, lam := [] } := Bd_cur p (c := { cx with cur := some x, tgt := x, lam := [] }) none h2
  obtain ⟨m4, hm4, cx4, h4d, h4, hc4, h4res, hch4, htgt4, e4⟩ := bt_exec hd hL p hp hpn hpB LL hLL I.n
    { cx with cur := none, tgt := x, lam := [] } [] [] le_rfl hcd hck h3 (CurOK_none p { cx with tgt := x, lam := [] })
    hx (chain_start d I.n x)
  have h0 : cx4.tgt = initR d := by
    have hz := layerOK_zero hd hL
    have hl0 := hLL 0 (Nat.zero_le _)
    obtain ⟨st, hst, hst'⟩ := (hl0.2 cx4.tgt).1 htgt4
    have := (hz.2 cx4.tgt).2 ⟨st, hst, hst'⟩
    simpa using this
  have hlam5 : cx4.lam.length ≤ p.n ∧ ∀ t ∈ cx4.lam, t ≤ p.n := ⟨h4.laml, h4.lam⟩
  have h5res : ({ cx4 with res := true :: encSchedL cx4.lam } : Ctx).res.length ≤ p.Rres := by
    show (true :: encSchedL cx4.lam).length ≤ p.Rres
    rw [hpR]; rw [hpn] at hlam5; exact res_len I.n cx4.lam hlam5.1 hlam5.2
  have h5 : Bd p { cx4 with res := true :: encSchedL cx4.lam } := { h4 with res := h5res }
  have e5 : Exec p.R (Prog.upd (W := W) fSetRes pt_fSetRes) ⟨cx4, [], [], []⟩ 1
      ⟨{ cx4 with res := true :: encSchedL cx4.lam }, [], [], []⟩ := Exec.upd (lenR p hp cx4 h4 hc4)
  have eY : Exec p.R yesBr ⟨{ cx with cur := some x }, l.map some ++ [none], [], stor LL I.n⟩
      (1 + (m3 + (m4 + 1))) ⟨{ cx4 with res := true :: encSchedL cx4.lam }, [], [], []⟩ :=
    Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5))
  have e : Exec p.R final ⟨cx, (x :: l).map some ++ [none], [], stor LL I.n⟩
      (1 + (1 + (m3 + (m4 + 1)) + 1)) ⟨{ cx4 with res := true :: encSchedL cx4.lam }, [], [], []⟩ :=
    Exec.seq e1 (Exec.iteT (b := fun c : Ctx => c.cur.isSome) (hb := pt_isCur) (p := yesBr) (q := noBr)
      (lenR p hp _ h1 hc1) rfl eY)
  refine ⟨_, ?_, _, h5, (fun z hz => hc4 z hz), e, cx4.lam, rfl, h0 ▸ hch4⟩
  have a3 : m3 ≤ (Sb I L + 1) * 4 := le_trans hm3 (Nat.mul_le_mul_right 4 (by
    simp only [List.length_cons] at hlen; omega))
  have a4 : m4 ≤ I.n * (5 * (Sb I L + 1) + 2) + 1 := hm4
  nlinarith
theorem final_exec (cx : Ctx) (lN : List SR) (Ls : ℕ → List SR) (hcd : cx.d = d) (hck : cx.k = I.n)
    (h : Bd p cx) (hc : CurOK p cx) (hlN : LayerOK I L I.n lN) (hLs : ∀ i < I.n, LayerOK I L i (Ls i)) :
    ∃ m ≤ 10 * (Sb I L + 1) * (I.n + 2), ∃ cx' : Ctx, Bd p cx' ∧ CurOK p cx' ∧
      Exec p.R final ⟨cx, lN.map some ++ [none], [], stor Ls I.n⟩ m ⟨cx', [], [], []⟩ ∧
      (lN = [] → cx'.res = [false]) ∧
      (lN ≠ [] → ∃ lam, cx'.res = true :: encSchedL lam ∧ Chain d I.n 0 lam (initR d)) := by
  have hLL : ∀ i ≤ I.n, LayerOK I L i ((fun i => if i = I.n then lN else Ls i) i) := by
    intro i hi
    by_cases h' : i = I.n
    · subst h'; simpa using hlN
    · simp only [h', if_false]; exact hLs i (by omega)
  have hstor : stor Ls I.n = stor (fun i => if i = I.n then lN else Ls i) I.n :=
    stor_congr _ _ _ (fun i hi => by simp [Nat.ne_of_lt hi])
  have hlenN : lN.length ≤ Sb I L := layerOK_length hL I.n le_rfl lN hlN
  have hsN : Small p lN := small_of_layer hd hL p hp hpn hpB I.n le_rfl lN hlN
  rw [hstor]
  cases lN with
  | nil =>
    obtain ⟨m, hm, cx', h', hc', e, hres⟩ := final_nil hd hL p hp hpn hpB hpR _ hLL cx hck h hc
    exact ⟨m, hm, cx', h', hc', e, fun _ => hres, fun h0 => absurd rfl h0⟩
  | cons x l =>
    have hx : x ∈ (fun i => if i = I.n then x :: l else Ls i) I.n := by simp
    obtain ⟨m, hm, cx', h', hc', e, hres⟩ := final_cons hd hL p hp hpn hpB hpR _ hLL cx hcd hck h hc x l hx
      hsN hlenN
    exact ⟨m, hm, cx', h', hc', e, (fun h0 => nomatch h0), fun _ => hres⟩
theorem dp_exec (cx : Ctx) (hcd : cx.d = d) (hck : cx.k = 0) (hbuf : cx.buf = []) (h : Bd p cx)
    (hc : CurOK p cx) :
    ∃ m ≤ 4 + (I.n * (100 * (Sb I L + 1) * (p.n + 2) * (p.Bs + 1) + 1) + 1) + 10 * (Sb I L + 1) * (I.n + 2),
      ∃ cx' : Ctx, Bd p cx' ∧ CurOK p cx' ∧ Exec p.R dpMain ⟨cx, [], [], []⟩ m ⟨cx', [], [], []⟩ ∧
      ∃ lN : List SR, LayerOK I L I.n lN ∧ (lN = [] → cx'.res = [false]) ∧
      (lN ≠ [] → ∃ lam, cx'.res = true :: encSchedL lam ∧ Chain d I.n 0 lam (initR d)) := by
  have e1 := exec_pushNone p hp .A ⟨cx, [], [], []⟩ h hc
  have hz := layerOK_zero hd hL
  have hsz : Small p [initR d] := small_of_layer hd hL p hp hpn hpB 0 (Nat.zero_le _) _ hz
  have e2 : Exec p.R (Prog.push .A hInit pt_hInit) ⟨cx, [none], [], []⟩ 1 ⟨cx, [some (initR d), none], [], []⟩ :=
    exec_congr (Exec.push (lenR p hp cx h hc)) (by simp [hInit, hcd, Cfg.set, Cfg.get])
  obtain ⟨m3, hm3, cx3, lN, Ls, h3d, h3k, _, h3, hc3, hlN, hLs, e3⟩ :=
    layers_exec hd hL p hp hpn hpB I.n 0 (by simp) cx [initR d] (fun _ => []) hcd hck hbuf h hc hz
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  obtain ⟨m4, hm4, cx4, h4, hc4, e4, hno, hyes⟩ := final_exec hd hL p hp hpn hpB hpR cx3 lN Ls h3d h3k h3 hc3 hlN hLs
  refine ⟨1 + (1 + (m3 + m4)), by omega, cx4, h4, hc4, ?_, lN, hlN, hno, hyes⟩
  exact Exec.seq (exec_congr e1 rfl) (Exec.seq e2 (Exec.seq (exec_congr e3 rfl) e4))
end
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM CutRankSched OAI.Algorithms.SubexponentialSAT
theorem Sb_pos (I : Instance) (L : ℕ) (hL : 1 ≤ L) : 1 ≤ Sb I L := by
  unfold Sb
  apply Nat.one_le_iff_ne_zero.mpr
  apply mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
  exact pow_ne_zero _ (by omega)
theorem id_sched (I : Instance) (L : ℕ) (h : I.n ≤ L) :
    IsSchedule I L (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩) := by
  refine ⟨fun i j hij _ => ?_, fun i j hr heq => hr.1.1 (Fin.ext ?_)⟩
  · exact hij
  · simpa [Fin.ext_iff] using heq
theorem ofFn_val (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem <;> simp
theorem ofFn_getD (n : ℕ) (lam : List ℕ) (h : lam.length = n) :
    List.ofFn (fun i : Fin n => lam.getD i.val 0) = lam := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD]
theorem Rof_le (n Bs Rd X : ℕ) (hX : 1 ≤ X) (hB : Bs ≤ 64 * (n + 1) ^ 3 * X) :
    Rof n Bs Rd (RresOf n) ≤ Rd + 2000 * (n + 2) ^ 4 * X := by
  unfold Rof RresOf
  have q2 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hB' : Bs ≤ 64 * (n + 2) ^ 3 * X := le_trans hB (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q2))
  have a1 : (n + 1) * (Bs + 2) ≤ (n + 2) * (64 * (n + 2) ^ 3 * X + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a2 : (n + 2) * (64 * (n + 2) ^ 3 * X + 2) = 64 * ((n + 2) ^ 4 * X) + 2 * (n + 2) := by ring
  have a3 : (n + 2) ^ 3 * X ≤ (n + 2) ^ 4 * X :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have a3' : 64 * (n + 2) ^ 3 * X = 64 * ((n + 2) ^ 3 * X) := by ring
  have a4 : n * (3 * n + 4) + 3 * (n * (2 * n + 5) + 2) + 3 * n ≤ 9 * ((n + 2) * (n + 2)) := by nlinarith
  have a5 : (n + 2) * (n + 2) ≤ (n + 2) ^ 4 * X := by
    have : (n + 2) * (n + 2) ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = ((n + 2) * (n + 2)) * ((n + 2) * (n + 2)) by ring]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact le_trans this (Nat.le_mul_of_pos_right _ hX)
  have a6 : n + 2 ≤ (n + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have a7 : 2000 * (n + 2) ^ 4 * X = 2000 * ((n + 2) ^ 4 * X) := by ring
  omega
theorem arith_m (n S X Bs m : ℕ) (hS : 1 ≤ S) (hX : 1 ≤ X) (hB : Bs ≤ 64 * (n + 1) ^ 3 * X)
    (hm : m ≤ 4 + (n * (100 * (S + 1) * (n + 2) * (Bs + 1) + 1) + 1) + 10 * (S + 1) * (n + 2)) :
    m + 4 ≤ 20000 * (n + 2) ^ 5 * X * S := by
  have q2 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hq3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hB' : Bs + 1 ≤ 65 * ((n + 2) ^ 3 * X) := by
    have := le_trans hB (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q2))
    have : 1 ≤ (n + 2) ^ 3 * X := Nat.mul_le_mul hq3 hX
    have e : 64 * (n + 2) ^ 3 * X = 64 * ((n + 2) ^ 3 * X) := by ring
    omega
  have h1 : (S + 1) * (Bs + 1) ≤ (2 * S) * (65 * ((n + 2) ^ 3 * X)) := Nat.mul_le_mul (by omega) hB'
  have h1' : 100 * (S + 1) * (n + 2) * (Bs + 1) ≤ 13000 * (S * (n + 2) ^ 4 * X) := by
    have e1 : 100 * (S + 1) * (n + 2) * (Bs + 1) = 100 * (n + 2) * ((S + 1) * (Bs + 1)) := by ring
    have e2 : 13000 * (S * (n + 2) ^ 4 * X) = 100 * (n + 2) * ((2 * S) * (65 * ((n + 2) ^ 3 * X))) := by ring
    rw [e1, e2]; exact Nat.mul_le_mul_left _ h1
  have h2 : n * (100 * (S + 1) * (n + 2) * (Bs + 1) + 1) ≤ (n + 2) * (13000 * (S * (n + 2) ^ 4 * X) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : (n + 2) * (13000 * (S * (n + 2) ^ 4 * X) + 1) = 13000 * (S * (n + 2) ^ 5 * X) + (n + 2) := by ring
  have hY : (n + 2) * 16 ≤ S * (n + 2) ^ 5 * X := by
    have h16 : 16 ≤ (n + 2) ^ 4 := by
      have := Nat.pow_le_pow_left (show 2 ≤ n + 2 by omega) 4
      simpa using this
    have : (n + 2) * 16 ≤ (n + 2) * (n + 2) ^ 4 := Nat.mul_le_mul_left _ h16
    have e : (n + 2) * (n + 2) ^ 4 = (n + 2) ^ 5 := by ring
    have : (n + 2) ^ 5 ≤ S * (n + 2) ^ 5 * X := by
      calc (n + 2) ^ 5 = 1 * (n + 2) ^ 5 * 1 := by ring
        _ ≤ S * (n + 2) ^ 5 * X := Nat.mul_le_mul (Nat.mul_le_mul_right _ hS) hX
    omega
  have h4 : 10 * (S + 1) * (n + 2) ≤ 20 * (S * (n + 2) * 1) := by
    have : 10 * (S + 1) * (n + 2) ≤ 10 * (2 * S) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
    have e : 10 * (2 * S) * (n + 2) = 20 * (S * (n + 2) * 1) := by ring
    omega
  have h5 : S * (n + 2) * 1 ≤ S * (n + 2) ^ 5 * X :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)) hX
  have e : 20000 * (n + 2) ^ 5 * X * S = 20000 * (S * (n + 2) ^ 5 * X) := by ring
  omega
theorem small_le (k n X S : ℕ) (hk : k ≤ 20000) (hX : 1 ≤ X) (hS : 1 ≤ S) :
    k ≤ 20000 * (n + 2) ^ 5 * X * S := by
  have h1 : 1 ≤ (n + 2) ^ 5 * X * S :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) hX) hS
  have e : 20000 * (n + 2) ^ 5 * X * S = 20000 * ((n + 2) ^ 5 * X * S) := by ring
  omega
theorem bd_init (p : Prm) (w : List Bool) (hRd : len (datOf w) ≤ p.Rd) (hBs : 6 ≤ p.Bs) :
    Bd p (initCtx w) where
  d := hRd
  k := Nat.zero_le _
  buf := fun x hx => by simp [initCtx] at hx
  bufl := Nat.zero_le _
  P := Nat.zero_le _
  j := Nat.zero_le _
  last := fun x hx => by simp [initCtx] at hx
  laml := Nat.zero_le _
  lam := fun t ht => by simp [initCtx] at ht
  tgt := by rw [show (initCtx w).tgt = e0 from rfl, len_e0]; exact hBs
  res := Nat.zero_le _
theorem cur_init (p : Prm) (w : List Bool) : CurOK p (initCtx w) := fun x hx => by
  simp [initCtx] at hx
theorem BsOf_le (I : Instance) (L : ℕ) (hLn : L < I.n) :
    BsOf I L ≤ 64 * (I.n + 1) ^ 3 * 2 ^ cutRank I := by
  unfold BsOf
  have : 64 * (L + 1) * (I.n + 1) ^ 2 ≤ 64 * (I.n + 1) * (I.n + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e : 64 * (I.n + 1) * (I.n + 1) ^ 2 = 64 * (I.n + 1) ^ 3 := by ring
  rw [e] at this
  exact Nat.mul_le_mul_right _ this
theorem six_le_BsOf (I : Instance) (L : ℕ) : 6 ≤ BsOf I L := by
  unfold BsOf
  have h1 : 1 ≤ L + 1 := by omega
  have h2 : 1 ≤ (I.n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ 2 ^ cutRank I := Nat.one_le_two_pow
  have : 1 * 1 * 1 ≤ (L + 1) * (I.n + 1) ^ 2 * 2 ^ cutRank I := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have e : 64 * (L + 1) * (I.n + 1) ^ 2 * 2 ^ cutRank I = 64 * ((L + 1) * (I.n + 1) ^ 2 * 2 ^ cutRank I) := by ring
  omega
theorem prog_spec (I : Instance) (L : ℕ) (hI : I.Valid) (hL : 1 ≤ L) :
    ∃ (m R : ℕ) (cx' : Ctx),
      Exec R prog ⟨initCtx (compact (encInstance I) (SqrtLogSpace.countWord L)), [], [], []⟩ m
        ⟨cx', [], [], []⟩ ∧
      (cx'.res.head?.getD false = true ↔ Feasible I L) ∧
      (Feasible I L → ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ cx'.res.tail = encSchedule lam) ∧
      cx'.res.length ≤ RresOf I.n ∧ len cx' ≤ R ∧
      R ≤ len (datOf (compact (encInstance I) (SqrtLogSpace.countWord L))) +
        2000 * (I.n + 2) ^ 4 * 2 ^ cutRank I ∧
      m + 2 ≤ 20000 * (I.n + 2) ^ 5 * 2 ^ cutRank I * Sb I L := by
  obtain ⟨hn, hm, hhi, hLd, hA, hR, hRl⟩ := datOf_compact I L hL
  generalize compact (encInstance I) (SqrtLogSpace.countWord L) = w at *
  generalize hdd : datOf w = d at *
  have hX : 1 ≤ 2 ^ cutRank I := Nat.one_le_two_pow
  have hS := Sb_pos I L hL
  have hcx0d : (initCtx w).d = d := hdd
  have h6 : 6 ≤ 64 * (I.n + 1) ^ 3 * 2 ^ cutRank I := by
    have : 1 ≤ (I.n + 1) ^ 3 * 2 ^ cutRank I := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) hX
    have e : 64 * (I.n + 1) ^ 3 * 2 ^ cutRank I = 64 * ((I.n + 1) ^ 3 * 2 ^ cutRank I) := by ring
    omega
  have hRres1 : 1 ≤ RresOf I.n := by unfold RresOf; omega
  by_cases hY : trivYes d = true
  · have hnL : I.n ≤ L := by
      by_cases hh : d.hi = true
      · exact le_of_lt (n_lt_of_hi I L hL (hhi.mp hh))
      · have hh' : d.hi = false := by simpa using hh
        have hl := hLd hh'
        simp only [trivYes, hh', Bool.false_or, Bool.or_eq_true] at hY
        rcases hY with h0 | h0
        · have : d.n = 0 := by simpa using h0
          omega
        · have h0' : d.n ≤ d.Lc := by simpa using h0
          unfold Dat.Lc at h0'; rw [hl] at h0'; omega
    let p : Prm := ⟨I.n, 6, len d, RresOf I.n, Rof I.n 6 (len d) (RresOf I.n)⟩
    have hp : PrmOK p := prmOK_of _ _ _ _
    have h0 : Bd p (initCtx w) := bd_init p w (by rw [hdd]) le_rfl
    have hc0 := cur_init p w
    have e : Exec p.R prog ⟨initCtx w, [], [], []⟩ (1 + 1) ⟨fSetYes (initCtx w), [], [], []⟩ :=
      Exec.iteT (lenR p hp _ h0 hc0) (show trivYes (datOf w) = true by rw [hdd]; exact hY)
        (Exec.upd (lenR p hp _ h0 hc0))
    have hres : (fSetYes (initCtx w)).res = true :: encSchedL (List.range I.n) := by
      show true :: encSchedL (List.range (initCtx w).d.n) = _
      rw [hcx0d, hn]
    have hresL : (fSetYes (initCtx w)).res.length ≤ p.Rres := by
      rw [hres]; exact res_len I.n _ (by simp) (fun t ht => by simp at ht; omega)
    have hbF : Bd p (fSetYes (initCtx w)) := { h0 with res := hresL }
    refine ⟨1 + 1, p.R, _, e, ?_, ?_, hresL, lenR p hp _ hbF (fun z hz => hc0 z hz),
      Rof_le _ _ _ _ hX h6, small_le _ _ _ _ (by omega) hX hS⟩
    · rw [hres]; simp only [List.head?_cons, Option.getD_some, true_iff]
      exact ⟨_, id_sched I L hnL⟩
    · intro _
      refine ⟨_, id_sched I L hnL, ?_⟩
      rw [hres, List.tail_cons]
      show _ = Encoding.encodeList _ (List.ofFn fun i : Fin I.n => i.val)
      rw [ofFn_val]; rfl
  · have hY' : trivYes d = false := by simpa using hY
    simp only [trivYes, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hY'
    obtain ⟨⟨hhiF, hn0⟩, hnLc⟩ := hY'
    have hl := hLd hhiF
    have hLn : L < I.n := by unfold Dat.Lc at hnLc; rw [hl, hn] at hnLc; omega
    by_cases hN : trivNo d = true
    · have hmL : I.m * L < I.n := by
        simp only [trivNo, decide_eq_true_eq] at hN; rwa [hm, hl, hn] at hN
      have hnf : ¬ Feasible I L := by
        rw [← clause_a I L hI hL]; unfold Algorithm1Accepts
        rintro (h | h | ⟨h, _⟩) <;> omega
      let p : Prm := ⟨I.n, 6, len d, RresOf I.n, Rof I.n 6 (len d) (RresOf I.n)⟩
      have hp : PrmOK p := prmOK_of _ _ _ _
      have h0 : Bd p (initCtx w) := bd_init p w (by rw [hdd]) le_rfl
      have hc0 := cur_init p w
      have e : Exec p.R prog ⟨initCtx w, [], [], []⟩ (1 + 1 + 1) ⟨fSetNo (initCtx w), [], [], []⟩ :=
        Exec.iteF (lenR p hp _ h0 hc0) (show trivYes (datOf w) = false by
            rw [hdd]; simp [trivYes, hhiF, hn0, hnLc])
          (Exec.iteT (lenR p hp _ h0 hc0) (show trivNo (datOf w) = true by rw [hdd]; exact hN)
            (Exec.upd (lenR p hp _ h0 hc0)))
      have hresL : (fSetNo (initCtx w)).res.length ≤ p.Rres := by show 1 ≤ RresOf I.n; exact hRres1
      have hbF : Bd p (fSetNo (initCtx w)) := { h0 with res := hresL }
      refine ⟨1 + 1 + 1, p.R, _, e, ?_, fun h => absurd h hnf, hresL,
        lenR p hp _ hbF (fun z hz => hc0 z hz), Rof_le _ _ _ _ hX h6,
        small_le _ _ _ _ (by omega) hX hS⟩
      · simp only [fSetNo, List.head?_cons, Option.getD_some, Bool.false_eq_true, false_iff]
        exact hnf
    · have hN' : trivNo d = false := by simpa using hN
      have hmL : ¬ I.m * L < I.n := by
        simp only [trivNo, decide_eq_false_iff_not] at hN'; rwa [hm, hl, hn] at hN'
      have hd : RepD I L d := ⟨hn, hm, hl, hhiF, by omega, hA, hR, hRl⟩
      let p : Prm := ⟨I.n, BsOf I L, len d, RresOf I.n, Rof I.n (BsOf I L) (len d) (RresOf I.n)⟩
      have hp : PrmOK p := prmOK_of _ _ _ _
      have h0 : Bd p (initCtx w) := bd_init p w (by rw [hdd]) (six_le_BsOf I L)
      have hc0 := cur_init p w
      obtain ⟨m, hm', cx', h', hc', e, lN, hlN, hno, hyes⟩ :=
        dp_exec hd hL p hp rfl rfl rfl (initCtx w) hcx0d rfl rfl h0 hc0
      have eP : Exec p.R prog ⟨initCtx w, [], [], []⟩ (m + 1 + 1) ⟨cx', [], [], []⟩ :=
        Exec.iteF (lenR p hp _ h0 hc0) (show trivYes (datOf w) = false by
            rw [hdd]; simp [trivYes, hhiF, hn0, hnLc])
          (Exec.iteF (lenR p hp _ h0 hc0) (show trivNo (datOf w) = false by rw [hdd]; exact hN') e)
      have hfe := feasible_iff_layer hd hI hL hLn hmL lN hlN
      have hBs := BsOf_le I L hLn
      refine ⟨m + 1 + 1, p.R, cx', eP, ?_, ?_, h'.res, lenR p hp cx' h' hc', Rof_le _ _ _ _ hX hBs, ?_⟩
      rotate_right
      · have := arith_m I.n (Sb I L) (2 ^ cutRank I) (BsOf I L) m hS hX hBs hm'
        omega
      all_goals by_cases hlN0 : lN = []
      · rw [hno hlN0]
        simp only [List.head?_cons, Option.getD_some, Bool.false_eq_true, false_iff]
        exact fun hf => (hfe.mpr hf) hlN0
      · obtain ⟨lam, hres, hch⟩ := hyes hlN0
        rw [hres]; simp only [List.head?_cons, Option.getD_some, true_iff]
        exact hfe.mp hlN0
      · intro hf; exact absurd hlN0 (hfe.mpr hf)
      · intro _
        obtain ⟨lam, hres, hch⟩ := hyes hlN0
        obtain ⟨hlen, xs, hx0, hst⟩ := hch
        have hLc : d.Lc = L := by unfold Dat.Lc; rw [hl, hn]; omega
        let lamF : Fin I.n → Fin L := fun i => ⟨lam.getD i.val 0, by
          have := (hst i.val (Nat.zero_le _) i.isLt).1
          rw [Nat.sub_zero, hLc] at this; exact this⟩
        have hsched : IsSchedule I L lamF := chain_sound hd lamF xs hx0 (fun k hk => by
          have := hst k (Nat.zero_le _) hk
          rw [Nat.sub_zero] at this
          exact ⟨this.2.1, this.2.2⟩)
        refine ⟨lamF, hsched, ?_⟩
        rw [hres, List.tail_cons]
        show _ = Encoding.encodeList _ (List.ofFn fun i : Fin I.n => lam.getD i.val 0)
        rw [ofFn_getD I.n lam (by omega)]; rfl
end CutRankSched.Impl.DPAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.DPAux
open Groundwork Groundwork.TM CutRankSched.Impl.VM CutRankSched OAI.Algorithms.SubexponentialSAT
theorem compact_len (E Lw : List Bool) : (compact E Lw).length ≤ 3 * E.length + 2 := by
  unfold compact
  simp only [List.length_cons, List.length_append, frame_length, List.length_take]
  omega
theorem enc_empty (c : Ctx) : enc (⟨c, [], [], []⟩ : Cf) [] [] [] [] = st (wd c) [] [] [] := by
  simp [enc, wds, mwds]
theorem res_bound (n E K : ℕ) (hn : n + 1 ≤ E) (hK : 9 ≤ K) (hK2 : 2 ≤ K) :
    RresOf n ≤ K * E ^ K := by
  unfold RresOf
  have hE : 1 ≤ E := by omega
  have h1 : n * (2 * n + 5) + 2 ≤ 9 * (E * E) := by nlinarith
  have h2 : E * E ≤ E ^ K := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hE hK2
  have h3 : 9 * E ^ K ≤ K * E ^ K := Nat.mul_le_mul_right _ hK
  omega
end CutRankSched.Impl.DPAux
namespace CutRankSched.Impl
open CutRankSched Groundwork Groundwork.TM OAI.Algorithms.SubexponentialSAT CutRankSched.Impl.VM CutRankSched.Impl.DPAux
theorem dp_fr : ∃ (P : Fr) (K : ℕ), ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
    ∃ (res : List Bool) (T : ℕ),
      P.Within (st (wd (compact (encInstance I) (SqrtLogSpace.countWord L))) [] [] []) T
        (st (wd res) [] [] []) ∧
      (res.head?.getD false = true ↔ Feasible I L) ∧
      (Feasible I L → ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ res.tail = encSchedule lam) ∧
      res.length ≤ K * ((encInstance I).length + 1) ^ K ∧
      T ≤ K * ((encInstance I).length + 1) ^ K * 2 ^ (K * cutRank I) * Sb I L := by
  obtain ⟨P1, c1, hP1, -⟩ := pt_initCtx
  obtain ⟨Pv, Kv, hcomp⟩ := compile_exists prog
  obtain ⟨P3, c3, hP3, -⟩ := pt_resF
  obtain ⟨-, cD, -, hDlen⟩ := pt_datOf
  refine ⟨P1.seq (Pv.seq P3),
    3 * (cD + c1 + c3 + Kv + 20000) ^ ((cD + c1 + c3 + Kv + 20000) + 2) *
      9 ^ ((cD + c1 + c3 + Kv + 20000) * ((cD + c1 + c3 + Kv + 20000) + 2)), ?_⟩
  generalize hB : cD + c1 + c3 + Kv + 20000 = B
  intro I L hI hL
  obtain ⟨m, R, cx', e, hfeas, hsch, hreslen, hlencx, hR, hm⟩ := prog_spec I L hI hL
  generalize hw : compact (encInstance I) (SqrtLogSpace.countWord L) = w at *
  obtain ⟨n1, hn1, r1⟩ := hP1 w [] [] [] []
  obtain ⟨n3, hn3, r3⟩ := hP3 cx' [] [] [] []
  simp only [List.append_nil] at r1 r3
  have W1 : P1.Within (st (wd w) [] [] []) n1 (st (wd (initCtx w)) [] [] []) := ⟨n1, le_rfl, r1⟩
  have W3 : P3.Within (st (wd cx') [] [] []) n3 (st (wd cx'.res) [] [] []) := ⟨n3, le_rfl, r3⟩
  have W2 := hcomp R m _ _ e [] [] [] []
  rw [enc_empty, enc_empty] at W2
  have W := W1.seq (W2.seq W3)
  set E := (encInstance I).length + 1 with hE
  have hlw : len w + 1 ≤ 9 * E := by
    rw [len_bools]; have := compact_len (encInstance I) (SqrtLogSpace.countWord L); rw [hw] at this
    omega
  have hnE : I.n + 2 ≤ 9 * E := by have := n_le_encInstance_length I; omega
  have hK9 : 9 ≤ 3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) := by
    have : 1 ≤ B ^ (B + 2) := Nat.one_le_pow _ _ (by omega)
    have h9 : 9 ≤ 9 ^ (B * (B + 2)) := by
      calc 9 = 9 ^ 1 := by norm_num
        _ ≤ 9 ^ (B * (B + 2)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have : 1 * 9 ≤ B ^ (B + 2) * 9 ^ (B * (B + 2)) := Nat.mul_le_mul this h9
    nlinarith
  have hKexp : B * (B + 2) ≤ 3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) := by
    have a : B * (B + 2) < 9 ^ (B * (B + 2)) := Nat.lt_pow_self (by norm_num)
    have b : 1 ≤ B ^ (B + 2) := Nat.one_le_pow _ _ (by omega)
    have : 1 * 9 ^ (B * (B + 2)) ≤ B ^ (B + 2) * 9 ^ (B * (B + 2)) := Nat.mul_le_mul_right _ b
    nlinarith
  refine ⟨cx'.res, n1 + (m * (Kv * (R + 1) ^ Kv) + n3), W, hfeas, hsch, ?_, ?_⟩
  · 
    exact le_trans hreslen (res_bound I.n E _ (by have := n_le_encInstance_length I; omega) hK9 (by omega))
  · 
    have hT := total_arith E (2 ^ cutRank I) (Sb I L) B c1 c3 cD Kv n1 R m n3 (len (datOf w)) (len w)
      (len cx') I.n (by omega) Nat.one_le_two_pow (Sb_pos I L hL) hB.symm hlw hnE hn1
      (hDlen w) hR (by omega) hlencx hn3
    refine le_trans hT ?_
    have hE1 : 1 ≤ E := by omega
    have a1 : E ^ (B * (B + 2)) ≤ E ^ (3 * B ^ (B + 2) * 9 ^ (B * (B + 2))) :=
      Nat.pow_le_pow_right hE1 hKexp
    have a2 : (2 ^ cutRank I) ^ (B + 2) ≤ 2 ^ (3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) * cutRank I) := by
      rw [← pow_mul]; apply Nat.pow_le_pow_right (by norm_num)
      rw [mul_comm (cutRank I)]
      have : B + 2 ≤ B * (B + 2) := Nat.le_mul_of_pos_left _ (by omega)
      exact Nat.mul_le_mul_right _ (by omega)
    calc 3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) * E ^ (B * (B + 2)) * (2 ^ cutRank I) ^ (B + 2) * Sb I L
        = (3 * B ^ (B + 2) * 9 ^ (B * (B + 2))) * E ^ (B * (B + 2)) * (2 ^ cutRank I) ^ (B + 2) * Sb I L := by
          ring
      _ ≤ (3 * B ^ (B + 2) * 9 ^ (B * (B + 2))) * E ^ (3 * B ^ (B + 2) * 9 ^ (B * (B + 2))) *
            2 ^ (3 * B ^ (B + 2) * 9 ^ (B * (B + 2)) * cutRank I) * Sb I L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) a2)
end CutRankSched.Impl
end
open CutRankSched Groundwork Groundwork.TM OAI.Algorithms.SubexponentialSAT
open CutRankSched.Impl
theorem solution : ∃ (P : Fr) (K : ℕ), ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
    ∃ (res : List Bool) (T : ℕ),
      P.Within (st (wd (compact (encInstance I) (SqrtLogSpace.countWord L))) [] [] []) T
        (st (wd res) [] [] []) ∧
      (res.head?.getD false = true ↔ Feasible I L) ∧
      (Feasible I L → ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ res.tail = encSchedule lam) ∧
      res.length ≤ K * ((encInstance I).length + 1) ^ K ∧
      T ≤ K * ((encInstance I).length + 1) ^ K * 2 ^ (K * cutRank I) * Sb I L :=
  CutRankSched.Impl.dp_fr

