-- Prove2me | solution 1 for MinDegST.Greedy.mainPart_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:00:02.940492+00:00
-- url     : https://prove2.me/submissions/0b526d03-f3b1-44fc-b37f-2a8fdf321964

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_74.hex_d9.Def_MinDegST_GreedyProgram

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

/-- Sequencing with an intermediate assertion `R` of cost at most `c`. -/
theorem r_seq' {a b : Stmt} (R : Regs → Prop) (c : ℕ)
    (ha : Runs V a σ (fun k σ1 => k ≤ c ∧ R σ1))
    (hb : ∀ k1 σ1, k1 ≤ c → R σ1 → Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2)) :
    Runs V (.seq a b) σ Q := by
  refine r_seq (r_mono ha ?_)
  rintro k σ1 ⟨hk, hR⟩
  exact hb k σ1 hk hR

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

/-- Name the current registers. -/
theorem r_name {V : ℕ} {s : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h : ∀ τ : Regs, τ = σ → Runs V s τ Q) : Runs V s σ Q := h σ rfl

/-- Name the registers after `s`. -/
theorem r_post {V : ℕ} {s : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (h : Runs V s σ (fun k σ' => ∀ τ : Regs, τ = σ' → Q k τ)) : Runs V s σ Q :=
  r_mono h (fun _ σ' h' => h' σ' rfl)

/-- **Counted loop rule**: register `x` holds the iteration number `m`, register `y` holds `N`,
the body (cost at most `c`) advances `x` by one and keeps `y`. -/
theorem r_count {V x y N c : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (h0 : I 0 σ) (hx : σ x = 0) (hy : σ y = N)
    (hstep : ∀ m < N, ∀ σ, I m σ → σ x = m → σ y = N →
      Runs V body σ (fun k σ' => k ≤ c ∧ I (m + 1) σ' ∧ σ' x = (m + 1 : ℕ) ∧ σ' y = N))
    (hQ : ∀ k σ', k ≤ N * (c + 2) + 1 → I N σ' → σ' x = N → σ' y = N → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  refine r_while (fun σ => ∃ m ≤ N, I m σ ∧ σ x = (m : ℕ) ∧ σ y = N)
    (fun σ => (N - (σ x).toNat) * (c + 2)) ⟨0, by omega, h0, by simpa using hx, hy⟩ ?_ ?_
  · rintro τ ⟨m, hm, hI, hxm, hyN⟩ hlt
    have hmN : m < N := by rw [hxm, hyN] at hlt; exact_mod_cast hlt
    refine r_mono (hstep m hmN τ hI hxm hyN) ?_
    rintro k τ' ⟨hk, hI', hx', hy'⟩
    refine ⟨⟨m + 1, by omega, hI', hx', hy'⟩, ?_⟩
    simp only [hx', hxm, Int.toNat_natCast]
    have e : N - m = (N - (m + 1)) + 1 := by omega
    rw [e, add_mul, one_mul]
    omega
  · rintro k τ ⟨m, hm, hI, hxm, hyN⟩ hnlt hk
    have hmN : m = N := by
      rw [hxm, hyN] at hnlt
      have : ¬ m < N := by exact_mod_cast hnlt
      omega
    subst hmN
    refine hQ k τ ?_ hI hxm hyN
    simp only [hx, Int.toNat_zero, Nat.sub_zero] at hk
    omega

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.Greedy
open MinDegST.RAM Function

section model
variable (n : ℕ) (A : ℕ → List ℕ)

theorem off_succ (v : ℕ) : off A (v + 1) = off A v + (len A v + 1) := by
  simp [off, List.range_succ]

theorem off_mono {v w : ℕ} (h : v ≤ w) : off A v ≤ off A w := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [off_succ]; omega

theorem bk_succ (v d : ℕ) :
    bk A (v + 1) d = if len A v = d then v :: bk A v d else bk A v d := by
  unfold bk
  rw [List.range_succ, List.filter_append, List.reverse_append]
  split_ifs with h <;> simp [h]

theorem mem_bk {v d w : ℕ} : w ∈ bk A v d ↔ w < v ∧ len A w = d := by
  simp [bk]

theorem bk_nodup (v d : ℕ) : (bk A v d).Nodup := by
  unfold bk
  exact List.nodup_reverse.mpr (List.nodup_range.filter _)

theorem ordUp_succ (d : ℕ) : ordUp n A (d + 1) = ordUp n A d ++ bk A n d := by
  simp [ordUp, List.range_succ, List.flatMap_append]

theorem mem_ordUp {d w : ℕ} : w ∈ ordUp n A d ↔ w < n ∧ len A w < d := by
  simp only [ordUp, List.mem_flatMap, List.mem_range, mem_bk]
  constructor
  · rintro ⟨e, he, hw, rfl⟩; exact ⟨hw, he⟩
  · rintro ⟨hw, hd⟩; exact ⟨_, hd, hw, rfl⟩

theorem ordUp_nodup (d : ℕ) : (ordUp n A d).Nodup := by
  induction d with
  | zero => simp [ordUp]
  | succ d ih =>
    rw [ordUp_succ]
    refine List.Nodup.append ih (bk_nodup _ _ _) ?_
    intro w h1 h2
    rw [mem_ordUp] at h1
    rw [mem_bk] at h2
    omega

theorem ordUp_length_le (h : ∀ v < n, len A v < n) (d : ℕ) (hd : d ≤ n) :
    (ordUp n A d).length ≤ n := by
  have hsub : ordUp n A d ⊆ List.range n := fun w hw =>
    List.mem_range.mpr ((mem_ordUp n A).mp hw).1
  simpa using ((ordUp_nodup n A d).subperm hsub).length_le

theorem greedy_snoc (P : List ℕ) (v : ℕ) : greedy A (P ++ [v]) = gstep A (greedy A P) v := by
  simp [greedy, List.foldl_append]

theorem greedy_sublist (P : List ℕ) : (greedy A P).Sublist P := by
  induction P using List.reverseRecOn with
  | nil => simp [greedy]
  | append_singleton P v ih =>
    rw [greedy_snoc]
    unfold gstep
    split_ifs
    · exact ih.append (List.Sublist.refl _)
    · exact ih.trans (List.sublist_append_left _ _)

theorem wb_step {d : ℕ} (h : d < n) : wb n A d = wl A (bk A n d) + 6 + wb n A (d + 1) := by
  unfold wb
  rw [show n - d = (n - (d + 1)) + 1 by omega, List.range'_succ]
  simp

end model

end MinDegST.Greedy
end

section
set_option autoImplicit false

namespace MinDegST.Greedy
open MinDegST.RAM Function

/-! ## Linked lists in memory -/

/-- `h` is the head of a list `l`; the cell `next + v` holds the successor of `v`. A vertex `v`
is encoded by `v + 1`, the empty list by `0`. -/
def LL (σ : Regs) (next : ℕ) : ℤ → List ℕ → Prop
  | h, [] => h = 0
  | h, v :: t => h = ((v + 1 : ℕ) : ℤ) ∧ LL σ next (σ (next + v)) t

theorem LL_congr {σ σ' : Regs} {next : ℕ} {h : ℤ} {l : List ℕ}
    (hc : ∀ v ∈ l, σ' (next + v) = σ (next + v)) (hl : LL σ next h l) : LL σ' next h l := by
  induction l generalizing h with
  | nil => exact hl
  | cons v t ih =>
    refine ⟨hl.1, ?_⟩
    rw [hc v (by simp)]
    exact ih (fun w hw => hc w (List.mem_cons_of_mem _ hw)) hl.2

/-! ## Correctness of the program on a relocated input -/

section run
variable (n : ℕ) (A : ℕ → List ℕ) (V B : ℕ) (σ0 : Regs)

/-- Registers and memory that the main loops never change. -/
structure Fix (σ : Regs) : Prop where
  r1 : σ 1 = (B : ℤ)
  r2 : σ 2 = (n : ℤ)
  r3 : σ 3 = 1
  r4 : σ 4 = (H n A B : ℤ)
  r5 : σ 5 = ((H n A B + n : ℕ) : ℤ)
  r6 : σ 6 = ((H n A B + 2 * n : ℕ) : ℤ)
  r7 : σ 7 = ((H n A B + 3 * n : ℕ) : ℤ)
  r8 : σ 8 = ((H n A B + 4 * n : ℕ) : ℤ)
  r19 : σ 19 = 0
  inp : ∀ p ≤ L n A, σ (B + p) = σ0 p

theorem Fix.frame {n : ℕ} {A : ℕ → List ℕ} {B : ℕ} {σ0 σ σ' : Regs} (h : Fix n A B σ0 σ)
    (hB : 64 ≤ B)
    (hk : ∀ a, (a ≤ 8 ∨ a = 19 ∨ (32 ≤ a ∧ a < H n A B)) → σ' a = σ a) : Fix n A B σ0 σ' where
  r1 := by rw [hk 1 (by omega)]; exact h.r1
  r2 := by rw [hk 2 (by omega)]; exact h.r2
  r3 := by rw [hk 3 (by omega)]; exact h.r3
  r4 := by rw [hk 4 (by omega)]; exact h.r4
  r5 := by rw [hk 5 (by omega)]; exact h.r5
  r6 := by rw [hk 6 (by omega)]; exact h.r6
  r7 := by rw [hk 7 (by omega)]; exact h.r7
  r8 := by rw [hk 8 (by omega)]; exact h.r8
  r19 := by rw [hk 19 (by omega)]; exact h.r19
  inp p hp := by
    rw [hk (B + p) (Or.inr (Or.inr (by unfold H; omega)))]
    exact h.inp p hp

variable {n A V B σ0}

theorem pos_le (hv : ℕ) (h : hv < n) : 3 + off A hv + len A hv ≤ L n A := by
  have h1 := off_mono A (show hv + 1 ≤ n by omega)
  rw [off_succ] at h1
  unfold L; omega

theorem n_le_off (g : ℕ) : g ≤ off A g := by
  induction g with
  | zero => omega
  | succ g ih => rw [off_succ]; omega

/-! ### First loop: record positions and fill the buckets -/

structure Inv1 (n : ℕ) (A : ℕ → List ℕ) (B : ℕ) (σ0 : Regs) (v : ℕ) (σ : Regs) : Prop where
  fix : Fix n A B σ0 σ
  r10 : σ 10 = ((3 + off A v : ℕ) : ℤ)
  r17 : σ 17 = 0
  pos : ∀ w < v, σ (H n A B + w) = ((3 + off A w : ℕ) : ℤ)
  buckets : ∀ d < n, LL σ (H n A B + 2 * n) (σ (H n A B + n + d)) (bk A v d)
  taken : ∀ w < n, σ (H n A B + 3 * n + w) = 0

theorem loop1_body (g : Good n A V B σ0) (v : ℕ) (hv : v < n) (σ : Regs)
    (h : Inv1 n A B σ0 v σ) (h9 : σ 9 = v) (h2 : σ 2 = n) :
    Runs V body1 σ (fun k σ' => k ≤ 13 ∧ Inv1 n A B σ0 (v + 1) σ' ∧ σ' 9 = ((v + 1 : ℕ) : ℤ) ∧
      σ' 2 = (n : ℤ)) := by
  obtain ⟨H0, hH⟩ : ∃ H0, H0 = H n A B := ⟨_, rfl⟩
  have hB := g.base
  have hbnd : H0 + 6 * n + 40 ≤ V := hH ▸ g.bound
  have hHB : B + L n A + 32 = H0 := by rw [hH]; rfl
  have hpos := pos_le (A := A) v hv
  have hd := g.deg_lt v hv
  have hr1 := h.fix.r1
  have hr3 : σ 3 = ((1 : ℕ) : ℤ) := h.fix.r3
  have hr4 : σ 4 = (H0 : ℤ) := hH ▸ h.fix.r4
  have hr5 : σ 5 = ((H0 + n : ℕ) : ℤ) := hH ▸ h.fix.r5
  have hr6 : σ 6 = ((H0 + 2 * n : ℕ) : ℤ) := hH ▸ h.fix.r6
  have hr10 := h.r10
  obtain ⟨p, hp⟩ : ∃ p, p = 3 + off A v := ⟨_, rfl⟩
  rw [← hp] at hr10 hpos
  have hbucket := h.buckets (len A v) hd
  rw [← hH] at hbucket
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = σ (H0 + n + len A v) := ⟨_, rfl⟩
  rw [← hx] at hbucket
  unfold body1
  refine r_seq (r_addN H0 v hr4 h9 (by omega) ?_)
  refine r_seq (r_storeN (H0 + v) (p : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hr10]) ?_)
  refine r_seq (r_addN B p (by simp (disch := omega) only [update_of_ne, hr1])
    (by simp (disch := omega) only [update_of_ne, hr10]) (by omega) ?_)
  refine r_seq (r_loadN (B + p) (len A v : ℤ) (by simp (disch := omega) only [update_self]) ?_ ?_)
  · simp (disch := omega) only [update_of_ne]
    rw [h.fix.inp p (by omega), hp]
    exact g.inp_deg v hv
  refine r_seq (r_addN p (len A v) (by simp (disch := omega) only [update_of_ne, hr10])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_addN (p + len A v) 1 (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hr3]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) (len A v) (by simp (disch := omega) only [update_of_ne, hr5])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H0 + n + len A v) x (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hx]) ?_)
  refine r_seq (r_addN (H0 + 2 * n) v (by simp (disch := omega) only [update_of_ne, hr6])
    (by simp (disch := omega) only [update_of_ne, h9]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 2 * n + v) x (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
  refine r_seq (r_addN v 1 (by simp (disch := omega) only [update_of_ne, h9])
    (by simp (disch := omega) only [update_of_ne, hr3]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + n + len A v) ((v + 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_addN v 1 (by simp (disch := omega) only [update_of_ne, h9])
    (by simp (disch := omega) only [update_of_ne, hr3]) (by omega) ?_
  refine ⟨by omega, ?_, update_self .., by simp (disch := omega) only [update_of_ne, h2]⟩
  refine ⟨h.fix.frame hB ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [← hH] at ha
    simp (disch := omega) only [update_of_ne]
  · simp (disch := omega) only [update_of_ne, update_self]
    rw [off_succ, hp]
    congr 1
    omega
  · simp (disch := omega) only [update_of_ne]
    exact h.r17
  · intro w hw
    rw [← hH]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
    · simp (disch := omega) only [update_of_ne]
      rw [hH]; exact h.pos w hw'
    · simp (disch := omega) only [update_of_ne, update_self]
      rw [hp]
  · intro d hdn
    rw [← hH, bk_succ]
    have hold : LL σ (H0 + 2 * n) (σ (H0 + n + d)) (bk A v d) := by
      rw [hH]; exact h.buckets d hdn
    split_ifs with hlen
    · subst hlen
      refine ⟨by simp (disch := omega) only [update_of_ne, update_self], ?_⟩
      have e : ∀ τ : Regs, τ (H0 + 2 * n + v) = x →
          (∀ w < v, τ (H0 + 2 * n + w) = σ (H0 + 2 * n + w)) →
          LL τ (H0 + 2 * n) (τ (H0 + 2 * n + v)) (bk A v (len A v)) := by
        intro τ h1 h2
        rw [h1]
        exact LL_congr (fun w hw => h2 w ((mem_bk A).mp hw).1) hbucket
      refine e _ (by simp (disch := omega) only [update_of_ne, update_self]) (fun w hw => ?_)
      simp (disch := omega) only [update_of_ne]
    · have hhead : ∀ τ : Regs, τ (H0 + n + d) = σ (H0 + n + d) →
          (∀ w < v, τ (H0 + 2 * n + w) = σ (H0 + 2 * n + w)) →
          LL τ (H0 + 2 * n) (τ (H0 + n + d)) (bk A v d) := by
        intro τ h1 h2
        rw [h1]
        exact LL_congr (fun w hw => h2 w ((mem_bk A).mp hw).1) hold
      refine hhead _ ?_ (fun w hw => ?_)
      · simp (disch := omega) only [update_of_ne]
      · simp (disch := omega) only [update_of_ne]
  · intro w hw
    rw [← hH]
    simp (disch := omega) only [update_of_ne]
    rw [hH]; exact h.taken w hw

/-! ### Second loop: greedy selection -/

/-- Data produced by the first loop; unchanged afterwards. -/
structure Data (n : ℕ) (A : ℕ → List ℕ) (B : ℕ) (σ : Regs) : Prop where
  pos : ∀ w < n, σ (H n A B + w) = ((3 + off A w : ℕ) : ℤ)
  buckets : ∀ d < n, LL σ (H n A B + 2 * n) (σ (H n A B + n + d)) (bk A n d)

/-- The memory represents the set `S` of selected vertices. -/
structure Sel (n : ℕ) (A : ℕ → List ℕ) (B : ℕ) (S : List ℕ) (σ : Regs) : Prop where
  taken : ∀ w < n, σ (H n A B + 3 * n + w) = if w ∈ S then 1 else 0
  cnt : σ 17 = (S.length : ℤ)
  out : ∀ i (hi : i < S.length), σ (H n A B + 4 * n + 1 + i) = ((S[i] : ℕ) : ℤ)

theorem Data.frame {σ σ' : Regs} (h : Data n A B σ)
    (hk : ∀ a, H n A B ≤ a → a < H n A B + 3 * n → σ' a = σ a) : Data n A B σ' where
  pos w hw := by rw [hk _ (by omega) (by omega)]; exact h.pos w hw
  buckets d hd := by
    rw [hk _ (by omega) (by omega)]
    refine LL_congr (fun v hv => ?_) (h.buckets d hd)
    have := ((mem_bk A).mp hv).1
    exact hk _ (by omega) (by omega)

theorem Sel.frame {S : List ℕ} {σ σ' : Regs} (h : Sel n A B S σ) (h17 : σ' 17 = σ 17)
    (hk : ∀ a, H n A B + 3 * n ≤ a → σ' a = σ a) (hH : 64 ≤ H n A B) : Sel n A B S σ' where
  taken w hw := by rw [hk _ (by omega)]; exact h.taken w hw
  cnt := by rw [h17]; exact h.cnt
  out i hi := by rw [hk _ (by omega)]; exact h.out i hi

/-- The neighbour scan counts the selected neighbours of `v`. -/
theorem nloop (g : Good n A V B σ0) (v : ℕ) (hv : v < n) (S : List ℕ) (σ : Regs)
    (hfix : Fix n A B σ0 σ) (hsel : Sel n A B S σ)
    (h10 : σ 10 = ((3 + off A v + 1 : ℕ) : ℤ))
    (h18 : σ 18 = ((3 + off A v + 1 + len A v : ℕ) : ℤ)) (h16 : σ 16 = 0) :
    Runs V (.whilelt 10 18 nbody) σ (fun k σ' => k ≤ 8 * len A v + 1 ∧
      σ' 16 = (((A v).countP (fun w => w ∈ S) : ℕ) : ℤ) ∧
      (∀ a, a ≠ 10 → a ≠ 12 → a ≠ 13 → a ≠ 16 → σ' a = σ a)) := by
  obtain ⟨H0, hH⟩ : ∃ H0, H0 = H n A B := ⟨_, rfl⟩
  have hB := g.base
  have hbnd : H0 + 6 * n + 40 ≤ V := hH ▸ g.bound
  have hHB : B + L n A + 32 = H0 := by rw [hH]; rfl
  have hpos := pos_le (A := A) v hv
  have hd := g.deg_lt v hv
  obtain ⟨p, hp⟩ : ∃ p, p = 3 + off A v := ⟨_, rfl⟩
  rw [← hp] at h10 h18 hpos
  refine r_while
    (fun τ => ∃ i ≤ len A v, τ 10 = ((p + 1 + i : ℕ) : ℤ) ∧
      τ 16 = ((((A v).take i).countP (fun w => w ∈ S) : ℕ) : ℤ) ∧
      (∀ a, a ≠ 10 → a ≠ 12 → a ≠ 13 → a ≠ 16 → τ a = σ a))
    (fun τ => (p + 1 + len A v - (τ 10).toNat) * 8)
    ⟨0, by omega, by simpa using h10, by simpa using h16, fun _ _ _ _ _ => rfl⟩ ?_ ?_
  · rintro τ ⟨i, hi, t10, t16, tf⟩ hlt
    have t18 : τ 18 = ((p + 1 + len A v : ℕ) : ℤ) := by
      rw [tf 18 (by omega) (by omega) (by omega) (by omega), h18]
    have hil : i < len A v := by rw [t10, t18] at hlt; omega
    have t1 : τ 1 = B := by rw [tf 1 (by omega) (by omega) (by omega) (by omega), hfix.r1]
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by
      rw [tf 3 (by omega) (by omega) (by omega) (by omega), hfix.r3]; rfl
    have t7 : τ 7 = ((H0 + 3 * n : ℕ) : ℤ) := by
      rw [tf 7 (by omega) (by omega) (by omega) (by omega), hfix.r7, hH]
    have hil' : i < (A v).length := hil
    obtain ⟨w, hw⟩ : ∃ w, w = (A v)[i] := ⟨_, rfl⟩
    have hwn : w < n := g.nb_lt v hv w (hw ▸ List.getElem_mem hil')
    have hinp : τ (B + (p + 1 + i)) = (w : ℤ) := by
      rw [tf _ (by omega) (by omega) (by omega) (by omega), hfix.inp _ (by omega), hp, hw]
      exact g.inp_nb v hv i hil
    have htk : τ (H0 + 3 * n + w) = if w ∈ S then 1 else 0 := by
      rw [tf _ (by omega) (by omega) (by omega) (by omega), hH]
      exact hsel.taken w hwn
    obtain ⟨b, hb⟩ : ∃ b : ℕ, b = if w ∈ S then 1 else 0 := ⟨_, rfl⟩
    have htk' : τ (H0 + 3 * n + w) = (b : ℤ) := by
      rw [htk, hb]; split_ifs <;> rfl
    have hb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
    have hc : ((A v).take i).countP (fun w => w ∈ S) ≤ i :=
      le_trans List.countP_le_length (List.length_take_le _ _)
    have hcs : ((A v).take (i + 1)).countP (fun w => w ∈ S) =
        ((A v).take i).countP (fun w => w ∈ S) + b := by
      rw [List.take_succ_eq_append_getElem hil', List.countP_append, ← hw, hb]
      simp [List.countP_cons]
    unfold nbody
    refine r_seq (r_addN B (p + 1 + i) t1 t10 (by omega) ?_)
    refine r_seq (r_loadN (B + (p + 1 + i)) (w : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, hinp]) ?_)
    refine r_seq (r_addN (H0 + 3 * n) w (by simp (disch := omega) only [update_of_ne, t7])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 3 * n + w) (b : ℤ) (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, htk']) ?_)
    refine r_seq (r_addN (((A v).take i).countP (fun w => w ∈ S)) b
      (by simp (disch := omega) only [update_of_ne, t16])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_addN (p + 1 + i) 1 (by simp (disch := omega) only [update_of_ne, t10])
      (by simp (disch := omega) only [update_of_ne, t3]) (by omega) ?_
    refine ⟨⟨i + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
    · rw [update_self]; congr 1
    · simp (disch := omega) only [update_of_ne, update_self]
      rw [hcs]
    · intro a a10 a12 a13 a16
      simp (disch := omega) only [update_of_ne]
      exact tf a a10 a12 a13 a16
    · rw [update_self, t10]
      simp only [Int.toNat_natCast]
      omega
  · rintro k τ ⟨i, hi, t10, t16, tf⟩ hnlt hk
    have t18 : τ 18 = ((p + 1 + len A v : ℕ) : ℤ) := by
      rw [tf 18 (by omega) (by omega) (by omega) (by omega), h18]
    have hil : i = len A v := by rw [t10, t18] at hnlt; omega
    refine ⟨?_, ?_, tf⟩
    · rw [h10] at hk
      simp only [Int.toNat_natCast] at hk
      omega
    · rw [t16, hil, len, List.take_length]

/-- Processing the vertex `v = R[14] - 1` performs one greedy step. -/
theorem vstep (g : Good n A V B σ0) (v : ℕ) (hv : v < n) (rest S : List ℕ) (σ : Regs)
    (hfix : Fix n A B σ0 σ) (hdata : Data n A B σ) (hsel : Sel n A B S σ)
    (h14 : σ 14 = ((v + 1 : ℕ) : ℤ)) (hll : LL σ (H n A B + 2 * n) (σ 14) (v :: rest))
    (hrest : ∀ w ∈ rest, w < n) (hS : S.length < n) :
    Runs V vbody σ (fun k σ' => k ≤ 8 * len A v + 17 ∧ Fix n A B σ0 σ' ∧ Data n A B σ' ∧
      Sel n A B (gstep A S v) σ' ∧ LL σ' (H n A B + 2 * n) (σ' 14) rest ∧ σ' 11 = σ 11) := by
  obtain ⟨H0, hH⟩ : ∃ H0, H0 = H n A B := ⟨_, rfl⟩
  have hB := g.base
  have hbnd : H0 + 6 * n + 40 ≤ V := hH ▸ g.bound
  have hHB : B + L n A + 32 = H0 := by rw [hH]; rfl
  have hpos := pos_le (A := A) v hv
  have hd := g.deg_lt v hv
  have hr1 := hfix.r1
  have hr3 : σ 3 = ((1 : ℕ) : ℤ) := hfix.r3
  have hr4 : σ 4 = (H0 : ℤ) := hH ▸ hfix.r4
  obtain ⟨p, hp⟩ : ∃ p, p = 3 + off A v := ⟨_, rfl⟩
  rw [← hp] at hpos
  have hnext : LL σ (H0 + 2 * n) (σ (H0 + 2 * n + v)) rest := by rw [hH]; exact hll.2
  have hposv : σ (H0 + v) = (p : ℤ) := by rw [hH, hp]; exact hdata.pos v hv
  have hinp : σ (B + p) = (len A v : ℤ) := by
    rw [hfix.inp p (by omega), hp]; exact g.inp_deg v hv
  unfold vbody
  refine r_seq (r_subN (v + 1) 1 h14 hr3 (by omega) (by omega) ?_)
  rw [show v + 1 - 1 = v by omega]
  refine r_seq (r_addN H0 v (by simp (disch := omega) only [update_of_ne, hr4])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_loadN (H0 + v) (p : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hposv]) ?_)
  refine r_seq (r_addN B p (by simp (disch := omega) only [update_of_ne, hr1])
    (by simp (disch := omega) only [update_self]) (by omega) ?_)
  refine r_seq (r_loadN (B + p) (len A v : ℤ) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, hinp]) ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, hr3]) (by omega) ?_)
  refine r_seq (r_addN (p + 1) (len A v) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_const (by omega) ?_)
  -- the state before the neighbour scan
  refine r_name (fun τ hτ => ?_)
  have t9 : τ 9 = (v : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t10 : τ 10 = ((p + 1 : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t18 : τ 18 = ((p + 1 + len A v : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t16 : τ 16 = 0 := by rw [hτ, update_self]
  have tf : ∀ a, a ≠ 9 → a ≠ 10 → a ≠ 12 → a ≠ 15 → a ≠ 16 → a ≠ 18 → τ a = σ a := by
    intro a a9 a10 a12 a15 a16 a18
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  clear hτ
  have fixτ : Fix n A B σ0 τ := hfix.frame hB (fun a ha => by
    rw [← hH] at ha
    exact tf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have selτ : Sel n A B S τ := hsel.frame
    (tf 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun a ha => by
      rw [← hH] at ha
      exact tf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (by omega)
  refine r_seq (r_mono (nloop g v hv S τ fixτ selτ (hp ▸ t10) (hp ▸ t18) t16) ?_)
  rintro k υ ⟨hk, u16, uf⟩
  have ufix : Fix n A B σ0 υ := fixτ.frame hB (fun a ha => by
    rw [← hH] at ha
    exact uf a (by omega) (by omega) (by omega) (by omega))
  have usel : Sel n A B S υ := selτ.frame (uf 17 (by omega) (by omega) (by omega) (by omega))
    (fun a ha => by
      rw [← hH] at ha
      exact uf a (by omega) (by omega) (by omega) (by omega))
    (by omega)
  have u9 : υ 9 = (v : ℤ) := by
    rw [uf 9 (by omega) (by omega) (by omega) (by omega), t9]
  have u11 : υ 11 = σ 11 := by
    rw [uf 11 (by omega) (by omega) (by omega) (by omega),
      tf 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have uhi : ∀ a, 32 ≤ a → υ a = σ a := by
    intro a ha
    rw [uf a (by omega) (by omega) (by omega) (by omega),
      tf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have udata : Data n A B υ := hdata.frame (fun a ha _ => uhi a (by omega))
  have unext : LL υ (H0 + 2 * n) (υ (H0 + 2 * n + v)) rest := by
    rw [uhi _ (by omega)]
    exact LL_congr (fun w hw => uhi _ (by omega)) hnext
  -- the end of the body, from any state representing the new selection
  have finish : ∀ (k' : ℕ) (χ : Regs), k' ≤ 6 → Fix n A B σ0 χ → Data n A B χ →
      Sel n A B (gstep A S v) χ → χ 9 = (v : ℤ) → χ 11 = σ 11 →
      LL χ (H0 + 2 * n) (χ (H0 + 2 * n + v)) rest →
      Runs V (.seq (.add 12 6 9) (.load 14 12)) χ (fun k2 σ' =>
        1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (k + (k' + k2))))))))) ≤ 8 * len A v + 17 ∧
          Fix n A B σ0 σ' ∧ Data n A B σ' ∧ Sel n A B (gstep A S v) σ' ∧
          LL σ' (H n A B + 2 * n) (σ' 14) rest ∧ σ' 11 = σ 11) := by
    intro k' χ hk' cfix cdata csel c9 c11 cll
    have c6 : χ 6 = ((H0 + 2 * n : ℕ) : ℤ) := hH ▸ cfix.r6
    refine r_seq (r_addN (H0 + 2 * n) v c6 c9 (by omega) ?_)
    refine r_loadN (H0 + 2 * n + v) (χ (H0 + 2 * n + v))
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne]) ?_
    have keep : ∀ a, a ≠ 12 → a ≠ 14 →
        update (update χ 12 ((H0 + 2 * n + v : ℕ) : ℤ)) 14 (χ (H0 + 2 * n + v)) a = χ a := by
      intro a a12 a14
      simp (disch := omega) only [update_of_ne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · clear * - hk hk'
      ring_nf
      omega
    · refine cfix.frame hB (fun a ha => ?_)
      rw [← hH] at ha
      exact keep a (by omega) (by omega)
    · exact cdata.frame (fun a ha _ => keep a (by omega) (by omega))
    · refine csel.frame (keep 17 (by omega) (by omega)) (fun a ha => ?_) (by omega)
      rw [← hH] at ha
      exact keep a (by omega) (by omega)
    · rw [← hH, update_self]
      refine LL_congr (fun w hw => ?_) cll
      exact keep _ (by omega) (by omega)
    · rw [keep 11 (by omega) (by omega), c11]
  have u19 : υ 19 = 0 := ufix.r19
  refine r_seq (r_ifle ?_ ?_)
  · intro hle
    have hfree : ∀ w ∈ A v, w ∉ S := by
      rw [u16, u19] at hle
      have h0 : (A v).countP (fun w => w ∈ S) = 0 := by omega
      intro w hw hwS
      exact (List.countP_eq_zero.mp h0) w hw (by simpa using hwS)
    have hstep : gstep A S v = S ++ [v] := by unfold gstep; rw [if_pos hfree]
    have u3 : υ 3 = ((1 : ℕ) : ℤ) := ufix.r3
    have u7 : υ 7 = ((H0 + 3 * n : ℕ) : ℤ) := hH ▸ ufix.r7
    have u8 : υ 8 = ((H0 + 4 * n : ℕ) : ℤ) := hH ▸ ufix.r8
    have u17 := usel.cnt
    unfold pick
    refine r_seq (r_addN (H0 + 3 * n) v u7 u9 (by omega) ?_)
    refine r_seq (r_storeN (H0 + 3 * n + v) ((1 : ℕ) : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, u3]) ?_)
    refine r_seq (r_addN S.length 1 (by simp (disch := omega) only [update_of_ne, u17])
      (by simp (disch := omega) only [update_of_ne, u3]) (by omega) ?_)
    refine r_seq (r_addN (H0 + 4 * n) (S.length + 1)
      (by simp (disch := omega) only [update_of_ne, u8])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_storeN (H0 + 4 * n + (S.length + 1)) (v : ℤ)
      (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, u9]) ?_
    refine r_name (fun χ hχ => ?_)
    have cf : ∀ a, a ≠ 12 → a ≠ 17 → a ≠ H0 + 3 * n + v → a ≠ H0 + 4 * n + (S.length + 1) →
        χ a = υ a := by
      intro a a1 a2 a3 a4
      rw [hχ]; simp (disch := omega) only [update_of_ne]
    have c17 : χ 17 = ((S.length + 1 : ℕ) : ℤ) := by
      rw [hχ]; simp (disch := omega) only [update_of_ne, update_self]
    have ctk : χ (H0 + 3 * n + v) = 1 := by
      rw [hχ]; simp (disch := omega) only [update_of_ne, update_self]; rfl
    have cout : χ (H0 + 4 * n + (S.length + 1)) = (v : ℤ) := by rw [hχ, update_self]
    clear hχ
    refine finish _ χ (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ufix.frame hB (fun a ha => ?_)
      rw [← hH] at ha
      exact cf a (by omega) (by omega) (by omega) (by omega)
    · refine udata.frame (fun a ha ha' => ?_)
      rw [← hH] at ha ha'
      exact cf a (by omega) (by omega) (by omega) (by omega)
    · rw [hstep]
      refine ⟨fun w hw => ?_, by rw [c17, List.length_append]; rfl, fun i hi => ?_⟩
      · rw [← hH]
        by_cases hwv : w = v
        · subst hwv
          rw [ctk, if_pos (by simp)]
        · rw [cf _ (by omega) (by omega) (by omega) (by omega), hH, usel.taken w hw]
          simp [hwv]
      · rw [← hH]
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · rw [cf _ (by omega) (by omega) (by omega) (by omega), hH, usel.out i hi',
            List.getElem_append_left hi']
        · rw [show H0 + 4 * n + 1 + S.length = H0 + 4 * n + (S.length + 1) by omega, cout]
          simp
    · rw [cf 9 (by omega) (by omega) (by omega) (by omega), u9]
    · rw [cf 11 (by omega) (by omega) (by omega) (by omega), u11]
    · rw [cf _ (by omega) (by omega) (by omega) (by omega)]
      refine LL_congr (fun w hw => ?_) unext
      have := hrest w hw
      exact cf _ (by omega) (by omega) (by omega) (by omega)
  · intro hnle
    have hnfree : ¬ ∀ w ∈ A v, w ∉ S := by
      intro hfree
      apply hnle
      have h0 : (A v).countP (fun w => w ∈ S) = 0 :=
        List.countP_eq_zero.mpr (fun w hw => by simpa using hfree w hw)
      rw [u16, u19, h0]
      rfl
    have hstep : gstep A S v = S := by unfold gstep; rw [if_neg hnfree]
    refine r_skip ?_
    exact finish _ υ (by omega) ufix udata (hstep.symm ▸ usel) u9 u11 unext

/-- Invariant of the outer loop of the greedy phase. -/
def Inv2 (n : ℕ) (A : ℕ → List ℕ) (B : ℕ) (σ0 : Regs) (d : ℕ) (σ : Regs) : Prop :=
  d ≤ n ∧ Fix n A B σ0 σ ∧ Data n A B σ ∧ Sel n A B (greedy A (ordUp n A d)) σ ∧
    σ 11 = (d : ℤ)

theorem body2_spec (g : Good n A V B σ0) (d : ℕ) (hd : d < n) (σ : Regs)
    (h : Inv2 n A B σ0 d σ) :
    Runs V body2 σ (fun k σ' => Inv2 n A B σ0 (d + 1) σ' ∧ k + 2 ≤ wl A (bk A n d) + 6) := by
  obtain ⟨H0, hH⟩ : ∃ H0, H0 = H n A B := ⟨_, rfl⟩
  have hB := g.base
  have hbnd : H0 + 6 * n + 40 ≤ V := hH ▸ g.bound
  have hHB : B + L n A + 32 = H0 := by rw [hH]; rfl
  obtain ⟨_, hfix, hdata, hsel, h11⟩ := h
  have hr5 : σ 5 = ((H0 + n : ℕ) : ℤ) := hH ▸ hfix.r5
  have hhead : LL σ (H0 + 2 * n) (σ (H0 + n + d)) (bk A n d) := by
    rw [hH]; exact hdata.buckets d hd
  unfold body2
  refine r_seq (r_addN (H0 + n) d hr5 h11 (by omega) ?_)
  refine r_seq (r_loadN (H0 + n + d) (σ (H0 + n + d)) (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne]) ?_)
  refine r_name (fun τ hτ => ?_)
  have t14 : τ 14 = σ (H0 + n + d) := by rw [hτ, update_self]
  have tf : ∀ a, a ≠ 12 → a ≠ 14 → τ a = σ a := by
    intro a a12 a14
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  clear hτ
  have tfix : Fix n A B σ0 τ := hfix.frame hB (fun a ha => by
    rw [← hH] at ha
    exact tf a (by omega) (by omega))
  have tdata : Data n A B τ := hdata.frame (fun a ha _ => tf a (by omega) (by omega))
  have tsel : Sel n A B (greedy A (ordUp n A d)) τ := hsel.frame (tf 17 (by omega) (by omega))
    (fun a ha => by
      rw [← hH] at ha
      exact tf a (by omega) (by omega))
    (by omega)
  have tll : LL τ (H0 + 2 * n) (τ 14) (bk A n d) := by
    rw [t14]
    exact LL_congr (fun w hw => tf _ (by omega) (by omega)) hhead
  have t11 : τ 11 = (d : ℤ) := by rw [tf 11 (by omega) (by omega), h11]
  -- walk the bucket
  refine r_seq (r_whileP
    (fun q υ => ∃ done rest : List ℕ, bk A n d = done ++ rest ∧ q = wl A rest ∧
      Fix n A B σ0 υ ∧ Data n A B υ ∧ Sel n A B (greedy A (ordUp n A d ++ done)) υ ∧
      LL υ (H0 + 2 * n) (υ 14) rest ∧ υ 11 = (d : ℤ))
    (wl A (bk A n d))
    ⟨[], bk A n d, rfl, rfl, tfix, tdata, by simpa using tsel, tll, t11⟩ ?_ ?_)
  · rintro q υ ⟨done, rest, hsplit, hq, ufix, udata, usel, ull, u11⟩ hlt
    have u19 : υ 19 = 0 := ufix.r19
    cases rest with
    | nil =>
      have : υ 14 = 0 := ull
      omega
    | cons v rest =>
      have hvmem : v ∈ bk A n d := by rw [hsplit]; simp
      have hvn : v < n := ((mem_bk A).mp hvmem).1
      have hrest : ∀ w ∈ rest, w < n := fun w hw =>
        ((mem_bk A).mp (show w ∈ bk A n d by rw [hsplit]; simp [hw])).1
      have hSlen : (greedy A (ordUp n A d ++ done)).length < n := by
        have h1 := (greedy_sublist A (ordUp n A d ++ done)).length_le
        have h2 := ordUp_length_le n A g.deg_lt (d + 1) hd
        rw [ordUp_succ, hsplit] at h2
        simp only [List.length_append, List.length_cons] at h1 h2
        omega
      have ull' : LL υ (H n A B + 2 * n) (υ 14) (v :: rest) := hH ▸ ull
      refine r_mono (vstep g v hvn rest _ υ ufix udata usel ull.1 ull' hrest hSlen) ?_
      rintro k χ ⟨hk, cfix, cdata, csel, cll, c11⟩
      refine ⟨wl A rest, ⟨done ++ [v], rest, by rw [hsplit]; simp, rfl, cfix, cdata, ?_,
        hH.symm ▸ cll, by rw [c11, u11]⟩, ?_⟩
      · rw [← List.append_assoc, greedy_snoc]; exact csel
      · rw [hq]
        simp only [wl, List.map_cons, List.sum_cons]
        omega
  · rintro k q υ ⟨done, rest, hsplit, hq, ufix, udata, usel, ull, u11⟩ hnlt hk
    have u19 : υ 19 = 0 := ufix.r19
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons v rest =>
        have : υ 14 = ((v + 1 : ℕ) : ℤ) := ull.1
        omega
    subst hrest
    rw [List.append_nil] at hsplit
    have u3 : υ 3 = ((1 : ℕ) : ℤ) := ufix.r3
    refine r_addN d 1 u11 u3 (by omega) ?_
    have keep : ∀ a, a ≠ 11 → update υ 11 ((d + 1 : ℕ) : ℤ) a = υ a := fun a ha =>
      update_of_ne ha _ _
    refine ⟨⟨by omega, ?_, ?_, ?_, update_self ..⟩, ?_⟩
    · refine ufix.frame hB (fun a ha => ?_)
      rw [← hH] at ha
      exact keep a (by omega)
    · exact udata.frame (fun a ha _ => keep a (by omega))
    · rw [ordUp_succ, hsplit]
      refine usel.frame (keep 17 (by omega)) (fun a ha => ?_) (by omega)
      rw [← hH] at ha
      exact keep a (by omega)
    · have hq0 : q = 0 := by rw [hq]; rfl
      clear * - hk hq0
      omega

/-- The whole main part: from a relocated input to an output buffer. -/
theorem chk_mainPart_spec (g : Good n A V B σ0) (σ : Regs) (h0 : σ 0 = (L n A : ℤ)) (h1 : σ 1 = (B : ℤ))
    (hinp : ∀ p ≤ L n A, σ (B + p) = σ0 p) (hz : ∀ a, H n A B ≤ a → σ a = 0) :
    Runs V mainPart σ (fun k σ' => k ≤ 15 * n + wb n A 0 + 19 ∧
      σ' 1 = ((H n A B + 4 * n : ℕ) : ℤ) ∧
      σ' (H n A B + 4 * n) = ((greedy A (ordUp n A n)).length : ℤ) ∧
      (∀ i (hi : i < (greedy A (ordUp n A n)).length),
        σ' (H n A B + 4 * n + 1 + i) = (((greedy A (ordUp n A n))[i] : ℕ) : ℤ))) := by
  obtain ⟨H0, hH⟩ : ∃ H0, H0 = H n A B := ⟨_, rfl⟩
  have hB := g.base
  have hbnd : H0 + 6 * n + 40 ≤ V := hH ▸ g.bound
  have hHB : B + L n A + 32 = H0 := by rw [hH]; rfl
  have hnL : n + 2 ≤ L n A := by
    have := n_le_off (A := A) n
    unfold L; omega
  have hz' : ∀ a, H0 ≤ a → σ a = 0 := fun a ha => hz a (hH ▸ ha)
  unfold mainPart
  refine r_seq' (fun τ => Inv1 n A B σ0 0 τ ∧ τ 9 = 0 ∧ τ 2 = (n : ℤ)) 14 ?_ ?_
  · unfold setup
    refine r_seq (r_const (by omega) ?_)
    refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, h1])
      (by simp (disch := omega) only [update_self]; rfl) (by omega) ?_)
    refine r_seq (r_loadN (B + 1) (n : ℤ) (by simp (disch := omega) only [update_self]) ?_ ?_)
    · simp (disch := omega) only [update_of_ne]
      rw [hinp 1 (by omega), g.inp_n]
    refine r_seq (r_addN B (L n A) (by simp (disch := omega) only [update_of_ne, h1])
      (by simp (disch := omega) only [update_of_ne, h0]) (by omega) ?_)
    refine r_seq (r_const (by omega) ?_)
    refine r_seq (r_addN (B + L n A) 32 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_self]; rfl) (by omega) ?_)
    rw [hHB]
    refine r_seq (r_addN H0 n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_addN (H0 + n) n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H0 + n + n = H0 + 2 * n by omega]
    refine r_seq (r_addN (H0 + 2 * n) n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H0 + 2 * n + n = H0 + 3 * n by omega]
    refine r_seq (r_addN (H0 + 3 * n) n (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    rw [show H0 + 3 * n + n = H0 + 4 * n by omega]
    refine r_seq (r_const (by omega) (r_seq (r_const (by omega)
      (r_seq (r_const (by omega) (r_post (r_const (by omega) ?_)))))))
    intro τ hτ
    have tf : ∀ a, 32 ≤ a → τ a = σ a := by
      intro a ha
      rw [hτ]; simp (disch := omega) only [update_of_ne]
    have t9 : τ 9 = 0 := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
    have t2 : τ 2 = (n : ℤ) := by
      rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
    refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, t9, t2⟩
    · refine ⟨?_, t2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hτ]; simp (disch := omega) only [update_of_ne, h1]
      · rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · rw [← hH, hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · rw [← hH, hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · rw [← hH, hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · rw [← hH, hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · rw [← hH, hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
      · intro p hp
        rw [tf _ (by omega)]
        exact hinp p hp
    · rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]; rfl
    · rw [hτ]; simp (disch := omega) only [update_self]
    · intro w hw; omega
    · intro d hd
      rw [← hH, tf _ (by omega), hz' _ (by omega)]
      rfl
    · intro w hw
      rw [← hH, tf _ (by omega), hz' _ (by omega)]
  rintro k1 τ hk1 ⟨hinv, t9, t2⟩
  refine r_seq (r_count (V := V) (x := 9) (y := 2) (N := n) (c := 13) (Inv1 n A B σ0) hinv t9 t2
    (fun v hv σ h h9 h2 => loop1_body g v hv σ h h9 h2) ?_)
  intro k2 υ hk2 hinv' u9 u2
  refine r_seq (r_const (by omega) ?_)
  refine r_name (fun χ hχ => ?_)
  have cf : ∀ a, a ≠ 11 → χ a = υ a := fun a ha => by rw [hχ, update_of_ne ha]
  have c11 : χ 11 = ((0 : ℕ) : ℤ) := by rw [hχ, update_self]; rfl
  have cinv : Inv2 n A B σ0 0 χ := by
    refine ⟨by omega, ?_, ?_, ?_, c11⟩
    · exact hinv'.fix.frame hB (fun a ha => cf a (by omega))
    · refine ⟨fun w hw => ?_, fun d hd => ?_⟩
      · rw [← hH, cf _ (by omega), hH]; exact hinv'.pos w hw
      · rw [← hH, cf _ (by omega), hH]
        refine LL_congr (fun w hw => cf _ ?_) (hinv'.buckets d hd)
        rw [← hH]; omega
    · have hnil : greedy A (ordUp n A 0) = [] := by simp [greedy, ordUp]
      rw [hnil]
      refine ⟨fun w hw => ?_, ?_, fun i hi => by simp at hi⟩
      · rw [← hH, cf _ (by omega), hH, hinv'.taken w hw]; simp
      · rw [cf 17 (by omega), hinv'.r17]; rfl
  clear hχ
  refine r_seq (r_whileP (V := V) (x := 11) (y := 2) (body := body2)
    (fun q ψ => ∃ d, Inv2 n A B σ0 d ψ ∧ q = wb n A d) (wb n A 0) ⟨0, cinv, rfl⟩ ?_ ?_)
  · rintro q ψ ⟨d, hI, hq⟩ hlt
    have hd : d < n := by
      have e1 := hI.2.2.2.2
      have e2 := hI.2.1.r2
      rw [e1, e2] at hlt
      exact_mod_cast hlt
    refine r_mono (body2_spec g d hd ψ hI) ?_
    rintro k ψ' ⟨hI', hk⟩
    refine ⟨wb n A (d + 1), ⟨d + 1, hI', rfl⟩, ?_⟩
    rw [hq, wb_step n A hd]
    omega
  rintro k3 q ψ ⟨d, ⟨hdn, pfix, pdata, psel, p11⟩, hq⟩ hnlt hk3
  have hdeq : d = n := by
    rw [p11, pfix.r2] at hnlt
    have : ¬ d < n := by exact_mod_cast hnlt
    omega
  rw [hdeq] at psel
  have hlen : (greedy A (ordUp n A n)).length ≤ n :=
    le_trans (greedy_sublist A _).length_le (ordUp_length_le n A g.deg_lt n le_rfl)
  have p8 : ψ 8 = ((H0 + 4 * n : ℕ) : ℤ) := hH ▸ pfix.r8
  refine r_seq (r_storeN (H0 + 4 * n) ((greedy A (ordUp n A n)).length : ℤ) p8 psel.cnt ?_)
  refine r_copy ?_
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← hH, update_self, update_of_ne (by omega), p8]
  · rw [← hH, update_of_ne (by omega), update_self]
  · intro i hi
    rw [← hH]
    simp (disch := omega) only [update_of_ne]
    rw [hH]
    exact psel.out i hi

end run

end MinDegST.Greedy
end

theorem solution : type_of% @MinDegST.Greedy.chk_mainPart_spec := @MinDegST.Greedy.chk_mainPart_spec
