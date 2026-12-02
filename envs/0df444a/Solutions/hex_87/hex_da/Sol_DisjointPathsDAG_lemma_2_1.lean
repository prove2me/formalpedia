-- Prove2me | solution 1 for DisjointPathsDAG.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:31:24.015676+00:00
-- url     : https://prove2.me/submissions/ec892697-f60b-49d9-a298-73710c76bd0a

import Mathlib
import Definitions.hex_a7.hex_83.Def_DisjointPathsDAG_SLP

section
set_option autoImplicit false

namespace DisjointPathsDAG.Dev.L21

open MvPolynomial

/-- SSA gates: operands are value slots (slot `0` is the zero value, slot `t+1` is gate `t`). -/
inductive SG where
  | const (c : ℕ)
  | input (i : ℕ)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  deriving DecidableEq

def SG.ok (t : ℕ) : SG → Prop
  | .const _ => True
  | .input _ => True
  | .add a b => a ≤ t ∧ b ≤ t
  | .sub a b => a ≤ t ∧ b ≤ t
  | .mul a b => a ≤ t ∧ b ≤ t

def SG.val {A : Type} [CommRing A] (κ x v : ℕ → A) : SG → A
  | .const c => κ c
  | .input i => x i
  | .add a b => v a + v b
  | .sub a b => v a - v b
  | .mul a b => v a * v b

def _root_.DisjointPathsDAG.Gate.dst : Gate → ℕ
  | .const d _ => d
  | .input d _ => d
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d

def _root_.DisjointPathsDAG.Gate.toS (cur : ℕ → ℕ) : Gate → SG
  | .const _ c => .const c
  | .input _ i => .input i
  | .add _ a b => .add (cur a) (cur b)
  | .sub _ a b => .sub (cur a) (cur b)
  | .mul _ a b => .mul (cur a) (cur b)

def scan : ℕ → (ℕ → ℕ) → List Gate → List SG
  | _, _, [] => []
  | t, cur, g :: gs => g.toS cur :: scan (t + 1) (Function.update cur g.dst (t + 1)) gs

def finCur : ℕ → (ℕ → ℕ) → List Gate → (ℕ → ℕ)
  | _, cur, [] => cur
  | t, cur, g :: gs => finCur (t + 1) (Function.update cur g.dst (t + 1)) gs

lemma scan_len : ∀ (gs : List Gate) (t : ℕ) (cur : ℕ → ℕ), (scan t cur gs).length = gs.length
  | [], _, _ => rfl
  | g :: gs, t, cur => by simp [scan, scan_len gs]

lemma finCur_le : ∀ (gs : List Gate) (t : ℕ) (cur : ℕ → ℕ), (∀ a, cur a ≤ t) →
    ∀ a, finCur t cur gs a ≤ t + gs.length
  | [], t, cur, h, a => by simpa [finCur] using h a
  | g :: gs, t, cur, h, a => by
    have := finCur_le gs (t + 1) (Function.update cur g.dst (t + 1)) (by
      intro b
      by_cases hb : b = g.dst
      · subst hb; simp
      · rw [Function.update_of_ne hb]; have := h b; omega) a
    simp only [finCur, List.length_cons]
    omega

lemma scan_ok : ∀ (gs : List Gate) (t : ℕ) (cur : ℕ → ℕ), (∀ a, cur a ≤ t) →
    ∀ j < gs.length, ((scan t cur gs).getD j (SG.const 0)).ok (t + j)
  | [], _, _, _, j, hj => by simp at hj
  | g :: gs, t, cur, h, j, hj => by
    cases j with
    | zero =>
      cases g <;> simp [scan, Gate.toS, SG.ok] <;> exact ⟨h _, h _⟩
    | succ j =>
      have := scan_ok gs (t + 1) (Function.update cur g.dst (t + 1)) (by
        intro b
        by_cases hb : b = g.dst
        · subst hb; simp
        · rw [Function.update_of_ne hb]; have := h b; omega) j (by simpa using hj)
      simpa [scan, Nat.add_assoc, Nat.add_comm 1 j] using this

lemma scan_sim {A : Type} [CommRing A] (κ x v : ℕ → A) : ∀ (gs : List Gate) (t : ℕ)
    (cur : ℕ → ℕ) (r : ℕ → A), (∀ a, r a = v (cur a)) →
    (∀ j < gs.length, v (t + 1 + j) = ((scan t cur gs).getD j (SG.const 0)).val κ x v) →
    ∀ a, gs.foldl (fun r g => g.exec κ x r) r a = v (finCur t cur gs a)
  | [], _, _, _, hr, _, a => by simpa [finCur] using hr a
  | g :: gs, t, cur, r, hr, hl, a => by
    simp only [List.foldl_cons, finCur]
    apply scan_sim κ x v gs (t + 1) _ _ _ _ a
    · intro b
      have h0 : v (t + 1) = (g.toS cur).val κ x v := by simpa [scan] using hl 0 (by simp)
      clear hl
      rcases g with ⟨d, c⟩ | ⟨d, c⟩ | ⟨d, p, q⟩ | ⟨d, p, q⟩ | ⟨d, p, q⟩ <;>
        by_cases hb : b = d <;>
        simp_all [Gate.exec, Gate.toS, Gate.dst, SG.val, Function.update_apply]
    · intro j hj
      have := hl (j + 1) (by simpa using hj)
      have e : t + 1 + (j + 1) = t + 1 + 1 + j := by omega
      rw [e] at this
      simpa [scan] using this


def fwdG (t : ℕ) : SG → Gate
  | .const c => .const (t + 1) (2 * c + 1)
  | .input i => .input (t + 1) i
  | .add a b => .add (t + 1) a b
  | .sub a b => .sub (t + 1) a b
  | .mul a b => .mul (t + 1) a b

def fwd (S : List SG) : ℕ → List Gate
  | 0 => []
  | k + 1 => fwd S k ++ [fwdG k (S.getD k (SG.const 0))]

lemma fwdG_exec {A : Type} [CommRing A] (κ κ' x r : ℕ → A) (hκ : ∀ c, κ' (2 * c + 1) = κ c)
    (t : ℕ) (g : SG) :
    (fwdG t g).exec κ' x r = Function.update r (t + 1) (g.val κ x r) := by
  cases g <;> simp [fwdG, Gate.exec, SG.val, hκ]

lemma SG.val_update {A : Type} [CommRing A] (κ x r : ℕ → A) (g : SG) (m : ℕ) (y : A)
    (hg : g.ok m) : g.val κ x (Function.update r (m + 1) y) = g.val κ x r := by
  cases g <;> simp only [SG.ok, SG.val] at hg ⊢
  all_goals
    obtain ⟨h1, h2⟩ := hg
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

lemma SG.ok_mono (g : SG) {m m' : ℕ} (h : g.ok m) (hm : m ≤ m') : g.ok m' := by
  cases g <;> simp only [SG.ok] at h ⊢ <;> first | trivial | omega

lemma fwd_state {A : Type} [CommRing A] (κ κ' x : ℕ → A) (hκ : ∀ c, κ' (2 * c + 1) = κ c)
    (S : List SG) (hok : ∀ t < S.length, (S.getD t (SG.const 0)).ok t) :
    ∀ k ≤ S.length, (fwd S k).foldl (fun r g => g.exec κ' x r) (fun _ => 0) 0 = 0 ∧
      (∀ s > k, (fwd S k).foldl (fun r g => g.exec κ' x r) (fun _ => 0) s = 0) ∧
      ∀ t < k, (fwd S k).foldl (fun r g => g.exec κ' x r) (fun _ => 0) (t + 1) =
        (S.getD t (SG.const 0)).val κ x
          ((fwd S k).foldl (fun r g => g.exec κ' x r) (fun _ => 0))
  | 0, _ => by simp [fwd]
  | k + 1, hk => by
    obtain ⟨h0, h1, h2⟩ := fwd_state κ κ' x hκ S hok k (by omega)
    set r := (fwd S k).foldl (fun r g => g.exec κ' x r) (fun _ => 0) with hr
    have hst : (fwd S (k + 1)).foldl (fun r g => g.exec κ' x r) (fun _ => 0) =
        Function.update r (k + 1) ((S.getD k (SG.const 0)).val κ x r) := by
      simp [fwd, List.foldl_append, ← hr, fwdG_exec κ κ' x r hκ]
    rw [hst]
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h0
    · intro s hs
      rw [Function.update_of_ne (by omega)]; exact h1 s (by omega)
    · intro t ht
      have hokk := (S.getD k (SG.const 0)).ok_mono (hok k (by omega)) (le_refl k)
      by_cases htk : t = k
      · subst htk
        rw [Function.update_self, SG.val_update _ _ _ _ _ _ hokk]
      · rw [Function.update_of_ne (by omega), h2 t (by omega),
          SG.val_update _ _ _ _ _ _ ((S.getD t (SG.const 0)).ok_mono (hok t (by omega)) (by omega))]


def tmpR (n : ℕ) : ℕ := n + 1
def aR (n s : ℕ) : ℕ := n + 2 + s
def xR (n t : ℕ) : ℕ := 2 * n + 3 + t

def revG (S : List SG) (k : ℕ) : SG → List Gate
  | .const _ => []
  | .input j => [.add (xR S.length (S.idxOf (SG.input j))) (xR S.length (S.idxOf (SG.input j)))
      (aR S.length (k + 1))]
  | .add a b => [.add (aR S.length a) (aR S.length a) (aR S.length (k + 1)),
      .add (aR S.length b) (aR S.length b) (aR S.length (k + 1))]
  | .sub a b => [.add (aR S.length a) (aR S.length a) (aR S.length (k + 1)),
      .sub (aR S.length b) (aR S.length b) (aR S.length (k + 1))]
  | .mul a b => [.mul (tmpR S.length) (aR S.length (k + 1)) b,
      .add (aR S.length a) (aR S.length a) (tmpR S.length),
      .mul (tmpR S.length) (aR S.length (k + 1)) a,
      .add (aR S.length b) (aR S.length b) (tmpR S.length)]

def sweep (S : List SG) : ℕ → List Gate
  | 0 => []
  | k + 1 => revG S k (S.getD k (SG.const 0)) ++ sweep S k

section rev

variable {R : Type} [CommRing R]

noncomputable def Xacc (S : List SG) (r : ℕ → MvPolynomial ℕ R) (i : ℕ) : MvPolynomial ℕ R :=
  if SG.input i ∈ S then r (xR S.length (S.idxOf (SG.input i))) else 0

noncomputable def Phi (S : List SG) (v : ℕ → MvPolynomial ℕ R) (k : ℕ) (r : ℕ → MvPolynomial ℕ R) (i : ℕ) :
    MvPolynomial ℕ R :=
  (∑ s ∈ Finset.range (k + 1), r (aR S.length s) * pderiv i (v s)) + Xacc S r i

lemma Phi_succ (S : List SG) (v : ℕ → MvPolynomial ℕ R) (k : ℕ) (r : ℕ → MvPolynomial ℕ R)
    (i : ℕ) : Phi S v (k + 1) r i =
      Phi S v k r i + r (aR S.length (k + 1)) * pderiv i (v (k + 1)) := by
  unfold Phi
  rw [Finset.sum_range_succ _ (k + 1)]
  ring

lemma Phi_bump_a (S : List SG) (v : ℕ → MvPolynomial ℕ R) (k : ℕ) (hk : k ≤ S.length)
    (r : ℕ → MvPolynomial ℕ R) (a : ℕ) (ha : a ≤ k) (y : MvPolynomial ℕ R) (i : ℕ) :
    Phi S v k (Function.update r (aR S.length a) (r (aR S.length a) + y)) i =
      Phi S v k r i + y * pderiv i (v a) := by
  unfold Phi Xacc
  have hx : ∀ t, aR S.length a ≠ xR S.length t := by intro t; simp [aR, xR]; omega
  have key : ∀ s ∈ Finset.range (k + 1),
      Function.update r (aR S.length a) (r (aR S.length a) + y) (aR S.length s) *
        pderiv i (v s) =
      r (aR S.length s) * pderiv i (v s) + if s = a then y * pderiv i (v a) else 0 := by
    intro s _
    by_cases h : s = a
    · subst h; simp [add_mul]
    · rw [Function.update_of_ne (by simp [aR]; omega)]; simp [h]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (k + 1)) a
    (fun _ => y * pderiv i (v a))]
  have hm : a ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  have : (if a ∈ Finset.range (k + 1) then y * pderiv i (v a) else 0) = y * pderiv i (v a) :=
    if_pos hm
  rw [this]
  split_ifs <;> first | (rw [Function.update_of_ne (hx _).symm]; ring) | ring

lemma Phi_tmp (S : List SG) (v : ℕ → MvPolynomial ℕ R) (k : ℕ)
    (r : ℕ → MvPolynomial ℕ R) (y : MvPolynomial ℕ R) (i : ℕ) :
    Phi S v k (Function.update r (tmpR S.length) y) i = Phi S v k r i := by
  unfold Phi Xacc
  have hx : ∀ t, tmpR S.length ≠ xR S.length t := by intro t; simp [tmpR, xR]; omega
  have key : ∀ s ∈ Finset.range (k + 1),
      Function.update r (tmpR S.length) y (aR S.length s) * pderiv i (v s) =
      r (aR S.length s) * pderiv i (v s) := by
    intro s _
    rw [Function.update_of_ne (by simp [aR, tmpR]; omega)]
  rw [Finset.sum_congr rfl key]
  split_ifs <;> first | rw [Function.update_of_ne (hx _).symm] | rfl

lemma Phi_bump_x (S : List SG) (v : ℕ → MvPolynomial ℕ R) (k : ℕ) (hk : k ≤ S.length)
    (r : ℕ → MvPolynomial ℕ R) (j : ℕ) (hj : SG.input j ∈ S) (y : MvPolynomial ℕ R) (i : ℕ) :
    Phi S v k (Function.update r (xR S.length (S.idxOf (SG.input j)))
      (r (xR S.length (S.idxOf (SG.input j))) + y)) i =
      Phi S v k r i + if i = j then y else 0 := by
  unfold Phi Xacc
  have key : ∀ s ∈ Finset.range (k + 1),
      Function.update r (xR S.length (S.idxOf (SG.input j)))
        (r (xR S.length (S.idxOf (SG.input j))) + y) (aR S.length s) * pderiv i (v s) =
      r (aR S.length s) * pderiv i (v s) := by
    intro s hs
    have := Finset.mem_range.1 hs
    rw [Function.update_of_ne (by simp [aR, xR]; omega)]
  rw [Finset.sum_congr rfl key]
  by_cases hij : i = j
  · subst hij
    simp [hj]
    ring
  · by_cases hi : SG.input i ∈ S
    · have hne : xR S.length (S.idxOf (SG.input i)) ≠ xR S.length (S.idxOf (SG.input j)) := by
        intro h
        have h' : S.idxOf (SG.input i) = S.idxOf (SG.input j) := by simp [xR] at h; omega
        have := (List.idxOf_inj hi).1 h'
        exact hij (by simpa using this)
      simp [hi, hij, Function.update_of_ne hne]
    · simp [hi, hij]


lemma rev_step (cst : ℕ → R) (S : List SG) (v : ℕ → MvPolynomial ℕ R) (k : ℕ)
    (hk : k < S.length)
    (hloc : v (k + 1) = (S.getD k (SG.const 0)).val (fun c => C (cst c)) X v)
    (hok : (S.getD k (SG.const 0)).ok k) (κ' x : ℕ → MvPolynomial ℕ R)
    (r : ℕ → MvPolynomial ℕ R) (hr : ∀ s ≤ S.length, r s = v s) (i : ℕ) :
    Phi S v (k + 1) r i =
      Phi S v k ((revG S k (S.getD k (SG.const 0))).foldl (fun r g => g.exec κ' x r) r) i := by
  have hmem : S.getD k (SG.const 0) ∈ S := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  generalize S.getD k (SG.const 0) = g at hloc hok hmem ⊢
  cases g with
  | const c =>
    simp only [revG, List.foldl_nil]
    rw [Phi_succ, hloc]; simp [SG.val]
  | input j =>
    simp only [revG, List.foldl_cons, List.foldl_nil, Gate.exec]
    rw [Phi_bump_x S v k (by omega) r j hmem _ i, Phi_succ, hloc]
    simp only [SG.val, pderiv_X]
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h, Ne.symm h]
  | add a b =>
    simp only [SG.ok] at hok
    obtain ⟨ha, hb⟩ := hok
    simp only [revG, List.foldl_cons, List.foldl_nil, Gate.exec]
    rw [Function.update_of_ne (show aR S.length (k + 1) ≠ aR S.length a by simp [aR]; omega)]
    rw [Phi_bump_a S v k (by omega) _ b hb _ i, Phi_bump_a S v k (by omega) _ a ha _ i,
      Phi_succ, hloc]
    simp only [SG.val, map_add]
    ring
  | sub a b =>
    simp only [SG.ok] at hok
    obtain ⟨ha, hb⟩ := hok
    simp only [revG, List.foldl_cons, List.foldl_nil, Gate.exec, sub_eq_add_neg]
    rw [Function.update_of_ne (show aR S.length (k + 1) ≠ aR S.length a by simp [aR]; omega)]
    rw [Phi_bump_a S v k (by omega) _ b hb _ i, Phi_bump_a S v k (by omega) _ a ha _ i,
      Phi_succ, hloc]
    simp only [SG.val, map_sub]
    ring
  | mul a b =>
    simp only [SG.ok] at hok
    obtain ⟨ha, hb⟩ := hok
    simp only [revG, List.foldl_cons, List.foldl_nil, Gate.exec]
    have n1 : ∀ c, c ≤ k → aR S.length (k + 1) ≠ aR S.length c := by
      intro c hc; simp [aR]; omega
    have n2 : ∀ c, c ≤ k → tmpR S.length ≠ aR S.length c := by
      intro c hc; unfold aR tmpR; omega
    have n3 : ∀ c, c ≤ k → c ≠ tmpR S.length := by
      intro c hc; simp [tmpR]; omega
    have n4 : aR S.length (k + 1) ≠ tmpR S.length := by unfold aR tmpR; omega
    have n5 : ∀ c d, c ≤ k → c ≠ aR S.length d := by
      intro c d hc; unfold aR; omega
    rw [Phi_bump_a S v k (by omega) _ b hb _ i, Phi_tmp, Phi_bump_a S v k (by omega) _ a ha _ i,
      Phi_tmp, Phi_succ, hloc]
    simp only [Function.update_self, Function.update_of_ne (n1 a ha), Function.update_of_ne
      (n1 b hb), Function.update_of_ne (n2 a ha), Function.update_of_ne (n2 b hb),
      Function.update_of_ne (n3 a ha), Function.update_of_ne (n3 b hb),
      Function.update_of_ne n4, Function.update_of_ne n4.symm,
      Function.update_of_ne (n5 a a ha), Function.update_of_ne (n5 b a hb),
      Function.update_of_ne (n5 a b ha), Function.update_of_ne (n5 b b hb)]
    rw [hr a (by omega), hr b (by omega)]
    simp only [SG.val, Derivation.leibniz, smul_eq_mul]
    ring


lemma exec_ne {A : Type} [CommRing A] (κ x r : ℕ → A) (g : Gate) (s : ℕ) (h : s ≠ g.dst) :
    g.exec κ x r s = r s := by
  cases g <;> simp only [Gate.exec, Gate.dst] at * <;> exact Function.update_of_ne h _ _

lemma foldl_pres {A : Type} [CommRing A] (κ x : ℕ → A) (n : ℕ) :
    ∀ (l : List Gate) (r : ℕ → A), (∀ g ∈ l, n < g.dst) → ∀ s ≤ n,
      l.foldl (fun r g => g.exec κ x r) r s = r s
  | [], _, _, _, _ => rfl
  | g :: l, r, h, s, hs => by
    simp only [List.foldl_cons]
    rw [foldl_pres κ x n l _ (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) s hs,
      exec_ne _ _ _ _ _ (by have := h g (by simp); omega)]

lemma revG_dst (S : List SG) (k : ℕ) (g : SG) : ∀ g' ∈ revG S k g, S.length < g'.dst := by
  cases g <;> simp [revG, Gate.dst, aR, xR, tmpR] <;> omega

lemma sweep_sound (cst : ℕ → R) (S : List SG) (v : ℕ → MvPolynomial ℕ R) (hv0 : v 0 = 0)
    (hloc : ∀ t < S.length, v (t + 1) = (S.getD t (SG.const 0)).val (fun c => C (cst c)) X v)
    (hok : ∀ t < S.length, (S.getD t (SG.const 0)).ok t) (κ' x : ℕ → MvPolynomial ℕ R) :
    ∀ k ≤ S.length, ∀ r : ℕ → MvPolynomial ℕ R, (∀ s ≤ S.length, r s = v s) → ∀ i,
      Phi S v k r i = Xacc S ((sweep S k).foldl (fun r g => g.exec κ' x r) r) i
  | 0, _, r, _, i => by simp [Phi, sweep, hv0]
  | k + 1, hk, r, hr, i => by
    rw [rev_step cst S v k (by omega) (hloc k (by omega)) (hok k (by omega)) κ' x r hr i]
    rw [sweep_sound cst S v hv0 hloc hok κ' x k (by omega) _ (fun s hs => by
      rw [foldl_pres κ' x S.length _ r (revG_dst S k _) s hs]; exact hr s hs) i]
    simp [sweep, List.foldl_append]

lemma sweep_len (S : List SG) : ∀ k, (sweep S k).length ≤ 4 * k
  | 0 => by simp [sweep]
  | k + 1 => by
    have := sweep_len S k
    have h4 : (revG S k (S.getD k (SG.const 0))).length ≤ 4 := by
      generalize S.getD k (SG.const 0) = g
      cases g <;> simp [revG]
    simp only [sweep, List.length_append]
    omega

lemma fwd_len (S : List SG) : ∀ k, (fwd S k).length = k
  | 0 => rfl
  | k + 1 => by simp [fwd, fwd_len S k]

lemma foldr_max_le (B : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (foldr_max_le B l (fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma fwdG_max (n t : ℕ) (g : SG) (hg : g.ok t) (ht : t < n) : (fwdG t g).maxReg ≤ 3 * n + 3 := by
  cases g <;> simp only [SG.ok] at hg <;> simp only [fwdG, Gate.maxReg] <;> omega

lemma revG_max (S : List SG) (k : ℕ) (g : SG) (hg : g.ok k) (hk : k < S.length) :
    ∀ g' ∈ revG S k g, g'.maxReg ≤ 3 * S.length + 3 := by
  have hi : S.idxOf (SG.input 0) ≤ S.length := List.idxOf_le_length
  have : ∀ j, S.idxOf (SG.input j) ≤ S.length := fun j => List.idxOf_le_length
  cases g <;> simp only [SG.ok] at hg <;>
    simp [revG, Gate.maxReg, aR, xR, tmpR] <;> first | omega | (rename_i j; have := this j; omega)

end rev

lemma sweep_dst (S : List SG) : ∀ k, ∀ g ∈ sweep S k, S.length < g.dst
  | 0, g, hg => by simp [sweep] at hg
  | k + 1, g, hg => by
    simp only [sweep, List.mem_append] at hg
    rcases hg with hg | hg
    · exact revG_dst S k _ g hg
    · exact sweep_dst S k g hg

lemma sweep_max (S : List SG) (hok : ∀ t < S.length, (S.getD t (SG.const 0)).ok t) :
    ∀ k ≤ S.length, ∀ g ∈ sweep S k, g.maxReg ≤ 3 * S.length + 3
  | 0, _, g, hg => by simp [sweep] at hg
  | k + 1, hk, g, hg => by
    simp only [sweep, List.mem_append] at hg
    rcases hg with hg | hg
    · exact revG_max S k _ (hok k (by omega)) (by omega) g hg
    · exact sweep_max S hok k (by omega) g hg

lemma fwd_max (S : List SG) (hok : ∀ t < S.length, (S.getD t (SG.const 0)).ok t) :
    ∀ k ≤ S.length, ∀ g ∈ fwd S k, g.maxReg ≤ 3 * S.length + 3
  | 0, _, g, hg => by simp [fwd] at hg
  | k + 1, hk, g, hg => by
    simp only [fwd, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact fwd_max S hok k (by omega) g hg
    · subst hg; exact fwdG_max S.length k _ (hok k (by omega)) (by omega)

theorem main (R : Type) [CommRing R] (cst : ℕ → R) (N : ℕ) (P : SLP) :
    ∃ P' : SLP, P'.outs.length = N ∧
      (∀ i < N, P'.formalOut (mixTable cst) i = pderiv i (P.formalOut cst 0)) ∧
      P'.size ≤ 10 * P.size ∧ P'.space ≤ 10 * (P.size + 1) := by
  by_cases hL : P.code = []
  · have hz : ∀ (Q : SLP), Q.code = [] → ∀ (cst' : ℕ → R) (j : ℕ), Q.formalOut cst' j = 0 := by
      intro Q hQ cst' j
      simp [SLP.formalOut, SLP.formal, SLP.eval, SLP.regsAfter, hQ]
    refine ⟨⟨[], List.replicate N 0⟩, by simp, ?_, by simp [SLP.size, hL], ?_⟩
    · intro i _
      rw [hz ⟨[], List.replicate N 0⟩ rfl, hz P hL]; simp
    · have : SLP.space ⟨[], List.replicate N 0⟩ ≤ 1 := by
        unfold SLP.space
        have := foldr_max_le 0 (([] : List Gate).map Gate.maxReg ++ List.replicate N 0)
          (by intro x hx; simp at hx; omega)
        simpa using this
      omega
  classical
  set S : List SG := scan 0 (fun _ => 0) P.code with hS
  have hLen : S.length = P.code.length := scan_len _ _ _
  have hLpos : 0 < S.length := by
    rw [hLen]; exact List.length_pos_of_ne_nil hL
  set L := S.length with hLdef
  set κ : ℕ → MvPolynomial ℕ R := fun c => C (cst c) with hκdef
  set κ' : ℕ → MvPolynomial ℕ R := fun c => C (mixTable cst c) with hκ'def
  have hκ : ∀ c, κ' (2 * c + 1) = κ c := by
    intro c
    have h1 : (2 * c + 1) % 2 = 1 := by omega
    have h2 : (2 * c + 1) / 2 = c := by omega
    simp [hκdef, hκ'def, mixTable, h1, h2]
  have hκ2 : κ' 2 = 1 := by simp [hκ'def, mixTable]
  have hok : ∀ t < S.length, (S.getD t (SG.const 0)).ok t := by
    intro t ht
    have := scan_ok P.code 0 (fun _ => 0) (by simp) t (by omega)
    simpa using this
  obtain ⟨h0, hbig, hloc⟩ := fwd_state κ κ' X hκ S hok S.length le_rfl
  set v := (fwd S L).foldl (fun r g => g.exec κ' X r) (fun _ => 0) with hv
  have hv0 : v 0 = 0 := h0
  -- the output slot
  obtain ⟨oS, hoSle, hoS⟩ : ∃ oS, oS ≤ L ∧ P.formalOut cst 0 = v oS := by
    cases ho : P.outs with
    | nil =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp [SLP.formalOut, SLP.formal, SLP.eval, ho, hv0]
    | cons o os =>
      refine ⟨finCur 0 (fun _ => 0) P.code o, ?_, ?_⟩
      · have := finCur_le P.code 0 (fun _ => 0) (by simp) o
        omega
      · simp only [SLP.formalOut, SLP.formal, SLP.eval, ho, List.map_cons, List.getD_cons_zero,
          SLP.regsAfter]
        exact scan_sim κ X v P.code 0 (fun _ => 0) (fun _ => 0) (fun a => by simp [hv0])
          (fun j hj => by
            have := hloc j (by omega)
            simpa [Nat.add_comm 1 j] using this) o
  set outReg : ℕ → ℕ := fun i => if SG.input i ∈ S then xR L (S.idxOf (SG.input i)) else 0
    with houtReg
  refine ⟨⟨fwd S L ++ (Gate.const (aR L oS) 2 :: sweep S L), (List.range N).map outReg⟩,
    by simp, ?_, ?_, ?_⟩
  · intro i hi
    set r1 : ℕ → MvPolynomial ℕ R := Function.update v (aR L oS) (κ' 2) with hr1
    set r' := (sweep S L).foldl (fun r g => g.exec κ' X r) r1 with hr'
    have hreg : (⟨fwd S L ++ (Gate.const (aR L oS) 2 :: sweep S L),
        (List.range N).map outReg⟩ : SLP).regsAfter κ' X = r' := by
      simp only [SLP.regsAfter, List.foldl_append, List.foldl_cons]
      rfl
    have hres : (⟨fwd S L ++ (Gate.const (aR L oS) 2 :: sweep S L),
        (List.range N).map outReg⟩ : SLP).formalOut (mixTable cst) i = r' (outReg i) := by
      simp only [SLP.formalOut, SLP.formal, SLP.eval]
      rw [hreg, List.map_map, List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    have hr1v : ∀ s ≤ L, r1 s = v s := by
      intro s hs
      rw [hr1, Function.update_of_ne (by unfold aR; omega)]
    have hdst : ∀ s ≤ L, r' s = r1 s := fun s hs =>
      foldl_pres κ' X L (sweep S L) r1 (sweep_dst S L) s hs
    have hX : r' (outReg i) = Xacc S r' i := by
      by_cases hm : SG.input i ∈ S
      · simp [houtReg, Xacc, hm]; rfl
      · simp [houtReg, Xacc, hm, hdst 0 (Nat.zero_le _), hr1v 0 (Nat.zero_le _), hv0]
    have hbig' : ∀ s, L < s → r1 s = 0 ∨ s = aR L oS := by
      intro s hs
      by_cases h : s = aR L oS
      · exact Or.inr h
      · exact Or.inl (by rw [hr1, Function.update_of_ne h]; exact hbig s hs)
    have hphi : Phi S v L r1 i = pderiv i (v oS) := by
      unfold Phi
      have hsum : ∀ s ∈ Finset.range (L + 1), r1 (aR L s) * pderiv i (v s) =
          if s = oS then pderiv i (v oS) else 0 := by
        intro s _
        by_cases h : s = oS
        · subst h; simp [hr1, hκ2]
        · have : aR L s ≠ aR L oS := by unfold aR; omega
          rw [hr1, Function.update_of_ne this, hbig _ (by unfold aR; omega)]
          simp [h]
      rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq' (Finset.range (L + 1)) oS
        (fun _ => pderiv i (v oS))]
      have hmem : oS ∈ Finset.range (L + 1) := Finset.mem_range.2 (by omega)
      rw [if_pos hmem]
      unfold Xacc
      split_ifs
      · rcases hbig' (xR L (S.idxOf (SG.input i))) (by unfold xR; omega) with h | h
        · rw [h, add_zero]
        · exfalso; unfold xR aR at h; have := (List.idxOf_le_length (a := SG.input i) (l := S)); omega
      · simp
    rw [hres, hX, hoS, ← hphi]
    exact (sweep_sound cst S v hv0 hloc hok κ' X L le_rfl r1 hr1v i).symm
  · simp only [SLP.size, List.length_append, List.length_cons, fwd_len]
    have := sweep_len S L
    rw [← hLen] at *
    omega
  · unfold SLP.space SLP.size
    have := foldr_max_le (3 * L + 3) ((fwd S L ++ (Gate.const (aR L oS) 2 :: sweep S L)).map
      Gate.maxReg ++ (List.range N).map outReg) (by
        intro x hx
        simp only [List.mem_append, List.mem_map, List.mem_cons] at hx
        rcases hx with ⟨g, hg | hg | hg, rfl⟩ | ⟨j, _, rfl⟩
        · exact fwd_max S hok L le_rfl g hg
        · subst hg; simp only [Gate.maxReg, aR]; omega
        · exact sweep_max S hok L le_rfl g hg
        · simp only [houtReg]
          split_ifs
          · have := (List.idxOf_le_length (a := SG.input j) (l := S)); unfold xR; omega
          · omega)
    rw [← hLen] at *
    dsimp only at *
    omega

end DisjointPathsDAG.Dev.L21

namespace DisjointPathsDAG

open MvPolynomial

theorem chk_lemma_2_1 :
    ∃ C : ℕ, ∀ (R : Type) [CommRing R] (cst : ℕ → R) (N : ℕ) (P : SLP),
      (∀ g ∈ P.code, ∀ d i : ℕ, g = Gate.input d i → i < N) →
      ∃ P' : SLP, P'.outs.length = N ∧
        (∀ i < N, P'.formalOut (mixTable cst) i = pderiv i (P.formalOut cst 0)) ∧
        P'.size ≤ C * P.size ∧ P'.space ≤ C * (P.size + 1) :=
  ⟨10, fun R _ cst N P _ => Dev.L21.main R cst N P⟩

end DisjointPathsDAG
end

theorem solution : type_of% @DisjointPathsDAG.chk_lemma_2_1 := @DisjointPathsDAG.chk_lemma_2_1
