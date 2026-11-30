-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_cells_tmpl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:18:10.00205+00:00
-- url     : https://prove2.me/submissions/a010954b-1c4d-45d0-8d98-60174776b0b0

import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction
import Definitions.hex_bc.hex_66.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Check
open NetworkEquilibriumCLS.LinearNash.FGHS22
theorem Kc (I : AbsInst) : (I.K : ℤ) = 2 * I.c ∧ (8 : ℤ) ≤ I.c := by
  unfold AbsInst.K AbsInst.c AbsInst.U
  have : 1 ≤ 2 ^ I.m := Nat.one_le_two_pow
  have h2 : ((2 ^ I.m : ℕ) : ℤ) ≥ 1 := by exact_mod_cast this
  constructor <;> push_cast at h2 ⊢ <;> omega

set_option maxHeartbeats 4000000 in
theorem tau_step (I : AbsInst) (h : ℤ) (hh : h = 4 ∨ h = 8) (i : ℤ) (hi0 : 0 ≤ i) (hiK : i + 1 ≤ I.K) :
    let a := I.tau i h
    let b := I.tau (i + 1) h
    0 ≤ a ∧ b ≤ 2 * h ∧ (b = a ∨ b = a + 1) ∧ (a = 0 → b = 1) ∧ (b = 2 * h → a = 2 * h - 1) ∧
      (b = a → a = 1 ∨ a = 2 * h - 1) ∧ (a = 0 ↔ i = 0) ∧ (b = 2 * h ↔ i + 1 = I.K) := by
  obtain ⟨hK, hc⟩ := Kc I
  simp only [AbsInst.tau]
  rcases hh with rfl | rfl <;> simp only [abs_le] <;> split_ifs <;> omega

theorem coord_split (V K : ℕ) (hK : 0 < K) (b : ℕ) (hb : b < V) (i : ℤ) (hi0 : 0 ≤ i)
    (hi : i < K ∨ (i = K ∧ b + 1 = V)) :
    max 0 (min ((V * K : ℕ) : ℤ) ((b : ℤ) * K + i)) = (b : ℤ) * K + i ∧
    min (((b : ℤ) * K + i) / (K : ℤ)) ((V : ℤ) - 1) = b := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hbV : (b : ℤ) + 1 ≤ V := by exact_mod_cast hb
  have hle : (b : ℤ) * K + i ≤ ((V * K : ℕ) : ℤ) := by
    push_cast
    rcases hi with h | ⟨h, _⟩ <;> nlinarith
  constructor
  · rw [min_eq_right hle, max_eq_right (by positivity)]
  · rcases hi with h | ⟨h, hV⟩
    · have : ((b : ℤ) * K + i) / K = b := by
        rw [add_comm, Int.add_mul_ediv_right _ _ hKz.ne', Int.ediv_eq_zero_of_lt hi0 h, zero_add]
      rw [this]; omega
    · subst h
      have : ((b : ℤ) * K + K) / K = b + 1 := by
        rw [show (b : ℤ) * K + K = (b + 1) * K by ring, Int.mul_ediv_cancel _ hKz.ne']
      rw [this]; omega

def hOf (t : BigType) : ℤ := if t = .G7 ∨ t = .O7 then 8 else 4

set_option maxHeartbeats 4000000 in
theorem gridPt_tmpl (I : AbsInst) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V) (i j : ℤ)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i < I.K ∨ (i = I.K ∧ bx + 1 = I.V))
    (hj : j < I.K ∨ (j = I.K ∧ by' + 1 = I.V))
    (ht : I.bigType (bx + 1) (by' + 1) ≠ .LA ∧ I.bigType (bx + 1) (by' + 1) ≠ .LB) :
    I.gridPt (bx * I.K + i) (by' * I.K + j) =
      tget (bigTmpl (I.bigType (bx + 1) (by' + 1))) (I.tau i (hOf (I.bigType (bx + 1) (by' + 1))))
        (I.tau j (hOf (I.bigType (bx + 1) (by' + 1)))) := by
  have hK : 0 < I.K := by unfold AbsInst.K AbsInst.U; positivity
  obtain ⟨hx1, hx2⟩ := coord_split I.V I.K hK bx hbx i hi0 hi
  obtain ⟨hy1, hy2⟩ := coord_split I.V I.K hK by' hby j hj0 hj
  unfold AbsInst.gridPt
  simp only [AbsInst.N] at *
  rw [hx1, hy1] at *
  simp only [hx2, hy2, add_sub_cancel_left]
  have e1 : ((bx : ℤ) + 1).toNat = bx + 1 := by omega
  have e2 : ((by' : ℤ) + 1).toNat = by' + 1 := by omega
  rw [e1, e2]
  generalize I.bigType (bx + 1) (by' + 1) = t at ht ⊢
  cases t <;> simp_all [hOf, bigTmpl]
def flagOK (t : BigType) (L R B T : Bool) : Bool :=
  (if L then (if B then t == .S else t == .E2) else true) &&
  (if B && !L then [BigType.G3, .G1, .E1].contains t else true) &&
  (if R && !T then [BigType.G3, .G2, .E1].contains t else true) &&
  (if R && T then t == .E1 else true) &&
  (if T && !R && !L then [BigType.O3, .O1, .E1].contains t else true) &&
  !([BigType.LA, .LB, .G5, .G6, .O5, .O6].contains t)

theorem Sp_mem (I : AbsInst) (hI : I.Valid) (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ I.V) :
    1 ≤ I.Sp v ∧ I.Sp v ≤ I.V := by
  unfold AbsInst.Sp; have := hI.S_mem v h1 h2; split_ifs <;> omega

theorem Pp_mem (I : AbsInst) (hI : I.Valid) (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ I.V) :
    1 ≤ I.Pp v ∧ I.Pp v ≤ I.V := by
  unfold AbsInst.Pp; have := hI.P_mem v h1 h2; split_ifs <;> omega

theorem V_two (I : AbsInst) (hI : I.Valid) : 2 ≤ I.V := by
  have h1 : 1 ≤ I.V := by unfold AbsInst.V; exact Nat.one_le_two_pow
  have := hI.S_mem 1 le_rfl h1
  have := hI.S_one
  omega

set_option maxHeartbeats 4000000 in
theorem flag_facts (I : AbsInst) (hI : I.Valid) (x y : ℕ) (hx1 : 1 ≤ x) (hxV : x ≤ I.V)
    (hy1 : 1 ≤ y) (hyV : y ≤ I.V) :
    (I.bigType x y = .LA ∨ I.bigType x y = .LB) ∨ (x = y ∧ I.SolV x) ∨
      flagOK (I.bigType x y) (decide (x = 1)) (decide (x = I.V)) (decide (y = 1)) (decide (y = I.V))
        = true := by
  have hV := V_two I hI
  have sx := Sp_mem I hI x hx1 hxV
  have sy := Sp_mem I hI y hy1 hyV
  have px := Pp_mem I hI x hx1 hxV
  unfold AbsInst.bigType
  split_ifs <;> simp only [flagOK, AbsInst.SolV] <;> subst_vars <;> simp <;> omega
def pairOK (h a a' : ℤ) : Bool :=
  decide (0 ≤ a ∧ a' ≤ 2 * h ∧ (a' = a ∨ a' = a + 1) ∧ (a = 0 → a' = 1) ∧ (a' = 2 * h → a = 2 * h - 1) ∧
    (a' = a → a = 1 ∨ a = 2 * h - 1))

def tmplOK2 (t : BigType) (L R B T : Bool) : Bool :=
  let h := hOf t
  (List.range 17).all fun an => (List.range 17).all fun bn => [0, 1].all fun (da : ℤ) =>
    [0, 1].all fun (db : ℤ) =>
      let a : ℤ := an
      let b : ℤ := bn
      !(pairOK h a (a + da) && pairOK h b (b + db)) ||
      labCheck (tget (bigTmpl t) a b) (tget (bigTmpl t) a (b + db)) (tget (bigTmpl t) (a + da) b)
        (tget (bigTmpl t) (a + da) (b + db)) (L && a == 0) (R && a + da == 2 * h) (B && b == 0)
        (T && b + db == 2 * h)

def allT : List BigType := [.G1,.G2,.G3,.G4,.G5,.G6,.G7,.O1,.O2,.O3,.O4,.O5,.O6,.O7,.E1,.E2,.S,.LA,.LB]
def fl : List Bool := [false, true]

set_option maxHeartbeats 4000000 in
theorem tmpl_all : (allT.all fun t => fl.all fun L => fl.all fun R => fl.all fun B => fl.all fun T =>
  !flagOK t L R B T || tmplOK2 t L R B T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem tmpl_use (t : BigType) (L R B T : Bool) (hf : flagOK t L R B T = true) (a a' b b' : ℤ)
    (ha : pairOK (hOf t) a a' = true) (hb : pairOK (hOf t) b b' = true) :
    labCheck (tget (bigTmpl t) a b) (tget (bigTmpl t) a b') (tget (bigTmpl t) a' b)
      (tget (bigTmpl t) a' b') (L && a == 0) (R && a' == 2 * hOf t) (B && b == 0)
      (T && b' == 2 * hOf t) = true := by
  have key := tmpl_all
  simp only [List.all_eq_true] at key
  have h1 := key t (by cases t <;> decide) L (by cases L <;> decide) R (by cases R <;> decide)
    B (by cases B <;> decide) T (by cases T <;> decide)
  rw [hf, Bool.not_true, Bool.false_or] at h1
  unfold tmplOK2 at h1
  simp only [List.all_eq_true] at h1
  have hh : hOf t ≤ 8 := by unfold hOf; split_ifs <;> norm_num
  have ha' := ha; have hb' := hb
  simp only [pairOK, decide_eq_true_eq] at ha' hb'
  have h2 := h1 a.toNat (List.mem_range.2 (by omega)) b.toNat (List.mem_range.2 (by omega))
    (a' - a) (by rcases ha'.2.2.1 with h | h <;> simp [h]) (b' - b)
    (by rcases hb'.2.2.1 with h | h <;> simp [h])
  have ea : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha'.1
  have eb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb'.1
  simp only [ea, eb, add_sub_cancel, ha, hb, Bool.and_true, Bool.not_true, Bool.false_or] at h2
  exact h2

theorem flag_lo (b : ℕ) (K : ℤ) (hK : 0 < K) (i : ℤ) (hi0 : 0 ≤ i) :
    ((b : ℤ) * K + i = 0) ↔ (b + 1 = 1 ∧ i = 0) := by
  constructor
  · intro h
    have hb : (0 : ℤ) ≤ b := by positivity
    have : (b : ℤ) * K = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact ⟨by exact_mod_cast (show (b : ℤ) + 1 = 1 by omega), by omega⟩
    · omega
  · rintro ⟨h1, h2⟩
    have : b = 0 := by omega
    subst this; simp [h2]

theorem flag_hi (b V : ℕ) (hb : b < V) (K : ℤ) (hK : 0 < K) (i : ℤ) (hi : i + 1 ≤ K) :
    ((b : ℤ) * K + i + 1 = ((V * K.toNat : ℕ) : ℤ)) ↔ (b + 1 = V ∧ i + 1 = K) := by
  have eK : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg hK.le
  push_cast; rw [eK]
  have hbV : (b : ℤ) + 1 ≤ V := by exact_mod_cast hb
  constructor
  · intro h
    rcases lt_or_eq_of_le hbV with h1 | h1
    · have : ((b : ℤ) + 2) * K ≤ V * K := by
        exact mul_le_mul_of_nonneg_right (by omega) hK.le
      nlinarith
    · refine ⟨by exact_mod_cast h1, ?_⟩
      rw [← h1] at h; nlinarith
  · rintro ⟨h1, h2⟩
    have : (V : ℤ) = b + 1 := by exact_mod_cast h1.symm
    rw [this]; nlinarith

set_option maxHeartbeats 4000000 in
theorem solution (I : AbsInst) (hI : I.Valid) (bx by' : ℕ) (hbx : bx < I.V) (hby : by' < I.V)
    (i j : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hi : i + 1 < I.K ∨ (i + 1 = I.K ∧ bx + 1 = I.V)) (hj : j + 1 < I.K ∨ (j + 1 = I.K ∧ by' + 1 = I.V))
    (ht : I.bigType (bx + 1) (by' + 1) ≠ .LA ∧ I.bigType (bx + 1) (by' + 1) ≠ .LB)
    (hR : ¬ I.CellInRegion (bx * I.K + i) (by' * I.K + j)) :
    labCheck (I.gridPt (bx * I.K + i) (by' * I.K + j)) (I.gridPt (bx * I.K + i) (by' * I.K + j + 1))
      (I.gridPt (bx * I.K + i + 1) (by' * I.K + j)) (I.gridPt (bx * I.K + i + 1) (by' * I.K + j + 1))
      (decide (bx * I.K + i = 0)) (decide (bx * I.K + i + 1 = I.N)) (decide (by' * I.K + j = 0))
      (decide (by' * I.K + j + 1 = I.N)) = true := by
  have hKpos : 0 < I.K := by unfold AbsInst.K AbsInst.U; positivity
  have hKz : (0 : ℤ) < I.K := by exact_mod_cast hKpos
  rcases flag_facts I hI (bx + 1) (by' + 1) (by omega) (by omega) (by omega) (by omega) with
    hlab | ⟨hxy, hsol⟩ | hfl
  · exact absurd hlab (by tauto)
  · exfalso; apply hR; left
    have hb : bx = by' := by omega
    subst hb
    refine ⟨bx + 1, by omega, by omega, hsol, ?_⟩
    have hiK' : i + 1 ≤ (I.K : ℤ) := by omega
    have hjK' : j + 1 ≤ (I.K : ℤ) := by omega
    push_cast
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · set t := I.bigType (bx + 1) (by' + 1) with htdef
    have hh : hOf t = 4 ∨ hOf t = 8 := by unfold hOf; split_ifs <;> simp
    have hiK : i + 1 ≤ I.K := by omega
    have hjK : j + 1 ≤ I.K := by omega
    have ti := tau_step I (hOf t) hh i hi0 hiK
    have tj := tau_step I (hOf t) hh j hj0 hjK
    have g1 : ∀ i' : ℤ, (i' = i ∨ i' = i + 1) → ∀ j' : ℤ, (j' = j ∨ j' = j + 1) →
        I.gridPt (bx * I.K + i') (by' * I.K + j') = tget (bigTmpl t) (I.tau i' (hOf t)) (I.tau j' (hOf t)) := by
      intro i' hi' j' hj'
      exact gridPt_tmpl I bx by' hbx hby i' j' (by omega) (by omega) (by omega) (by omega) ht
    rw [show (bx : ℤ) * I.K + i + 1 = bx * I.K + (i + 1) by ring,
      show (by' : ℤ) * I.K + j + 1 = by' * I.K + (j + 1) by ring,
      g1 i (Or.inl rfl) j (Or.inl rfl), g1 i (Or.inl rfl) (j + 1) (Or.inr rfl),
      g1 (i + 1) (Or.inr rfl) j (Or.inl rfl), g1 (i + 1) (Or.inr rfl) (j + 1) (Or.inr rfl)]
    have hN : ((I.N : ℕ) : ℤ) = ((I.V * (I.K : ℤ).toNat : ℕ) : ℤ) := by simp [AbsInst.N]
    have fL : decide ((bx : ℤ) * I.K + i = 0) = (decide (bx + 1 = 1) && I.tau i (hOf t) == 0) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rw [flag_lo bx _ hKz i hi0, ti.2.2.2.2.2.2.1]
    have fB : decide ((by' : ℤ) * I.K + j = 0) = (decide (by' + 1 = 1) && I.tau j (hOf t) == 0) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rw [flag_lo by' _ hKz j hj0, tj.2.2.2.2.2.2.1]
    have fR : decide ((bx : ℤ) * I.K + (i + 1) = I.N) =
        (decide (bx + 1 = I.V) && I.tau (i + 1) (hOf t) == 2 * hOf t) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rw [hN, ← add_assoc, flag_hi bx I.V hbx _ hKz i hiK, ti.2.2.2.2.2.2.2]
    have fT : decide ((by' : ℤ) * I.K + (j + 1) = I.N) =
        (decide (by' + 1 = I.V) && I.tau (j + 1) (hOf t) == 2 * hOf t) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rw [hN, ← add_assoc, flag_hi by' I.V hby _ hKz j hjK, tj.2.2.2.2.2.2.2]
    rw [fL, fB, fR, fT]
    apply tmpl_use t _ _ _ _ hfl
    · simp only [pairOK, decide_eq_true_eq]
      obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := ti; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · simp only [pairOK, decide_eq_true_eq]
      obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := tj; exact ⟨h1, h2, h3, h4, h5, h6⟩
