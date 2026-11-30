-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.admissible_prog18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:33.878002+00:00
-- url     : https://prove2.me/submissions/5f6877ba-b017-41ef-852f-040bb9bca78f

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_a0.hex_cd.Thm_LindbladStructLearn_Mach_B_admissible_prog55

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.adm_comp (st : Stmt) (h : st.Adm) : ∀ base, ∀ op ∈ st.comp base, AdmI op := by
  induction st with
  | ins i => intro base op hop; simp [Stmt.comp] at hop; subst hop; exact h
  | seq a b iha ihb =>
    intro base op hop; simp only [Stmt.comp, List.mem_append] at hop
    rcases hop with hop | hop
    · exact iha h.1 _ op hop
    · exact ihb h.2 _ op hop
  | loop x y b ih =>
    intro base op hop; simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | hop) | hop
    · subst hop; trivial
    · exact ih h _ op hop
    · subst hop; trivial
  | ite x y a b iha ihb =>
    intro base op hop; simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma Stmt2.adm_comp (st : Stmt2) (h : Stmt2.Adm st) : ∀ base, ∀ op ∈ st.comp base, AdmI op := by
  induction st with
  | ins i => intro base op hop; simp [Stmt2.comp] at hop; subst hop; exact h
  | seq a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append] at hop
    rcases hop with hop | hop
    · exact iha h.1 _ op hop
    · exact ihb h.2 _ op hop
  | loop x y b ih =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | hop) | hop
    · subst hop; trivial
    · exact ih h _ op hop
    · subst hop; trivial
  | ite x y a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
  | iteR r a b iha ihb =>
    intro base op hop; simp only [Stmt2.comp, List.mem_append, List.mem_singleton] at hop
    rcases hop with ((hop | hop) | hop) | hop
    · subst hop; trivial
    · exact ihb h.2 _ op hop
    · subst hop; trivial
    · exact iha h.1 _ op hop
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_ofNat (m : ℕ) [m.AtLeastTwo] : ∃ q : ℚ, (OfNat.ofNat m : ℝ) = (q : ℝ) := ⟨OfNat.ofNat m, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_zero : ∃ q : ℚ, (0 : ℝ) = (q : ℝ) := ⟨0, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_one : ∃ q : ℚ, (1 : ℝ) = (q : ℝ) := ⟨1, by simp⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_div {a b : ℝ} (ha : ∃ q : ℚ, a = q) (hb : ∃ q : ℚ, b = q) : ∃ q : ℚ, a / b = q := by
  obtain ⟨p, rfl⟩ := ha; obtain ⟨q, rfl⟩ := hb; exact ⟨p / q, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_neg {a : ℝ} (ha : ∃ q : ℚ, a = q) : ∃ q : ℚ, -a = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨-p, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_inv {a : ℝ} (ha : ∃ q : ℚ, a = q) : ∃ q : ℚ, a⁻¹ = q := by
  obtain ⟨p, rfl⟩ := ha; exact ⟨p⁻¹, by push_cast; rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INIT13_adm : Stmt2.Adm INIT13 := by
  simp [INIT13, initBody13, letBody13, sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn,
    rad, rsu, rmu, rdi, skp, p2r, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma UPD13_adm : Stmt2.Adm UPD13 := by
  simp [UPD13, updBody13, sq, Stmt2.Adm, AdmI, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn,
    rad, rsu, rmu, rdi, skp, p2r, exQ_ofNat, exQ_zero, exQ_one, exQ_div, exQ_inv, exQ_neg]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prog18_eq (k : ℕ) : prog18 k = M18 k ++ tail18 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_eq (k : ℕ) :
    tail18 k = t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma exQ_k18' (k : ℕ) : ∃ q : ℚ, (5 * 4 ^ k : ℝ) = q := ⟨5 * 4 ^ k, by push_cast; ring⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma IDXZ_adm18  : Stmt2.Adm IDXZ := by
  simp only [IDXZ, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CNTs_adm18  : Stmt2.Adm CNTs := by
  simp only [CNTs, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma FILs_adm18  : Stmt2.Adm FILs := by
  simp only [FILs, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RECb_adm18 (body : Stmt2) (hbody : Stmt2.Adm body) : Stmt2.Adm (RECb body) := by
  simp only [RECb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', hbody]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RECS_adm18 (body : Stmt2) (hbody : Stmt2.Adm body) : Stmt2.Adm (RECS body) := by
  simp only [RECS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', RECb_adm18, hbody]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma DEGb_adm18  : Stmt2.Adm DEGb := by
  simp only [DEGb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma IDX_adm18  : Stmt2.Adm IDX := by
  simp only [IDX, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', IDXZ_adm18, CNTs_adm18, FILs_adm18, RECS_adm18, DEGb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MEMb_adm18  : Stmt2.Adm MEMb := by
  simp only [MEMb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MEMS_adm18 (a L : ℕ) : Stmt2.Adm (MEMS a L) := by
  simp only [MEMS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', MEMb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ENT_adm18  : Stmt2.Adm ENT := by
  simp only [ENT, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', MEMS_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma SITE_adm18  : Stmt2.Adm SITE := by
  simp only [SITE, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', ENT_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma NEWL_adm18  : Stmt2.Adm NEWL := by
  simp only [NEWL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', SITE_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma GCPb_adm18  : Stmt2.Adm GCPb := by
  simp only [GCPb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma GCP_adm18 (count : ℕ) : Stmt2.Adm (GCP count) := by
  simp only [GCP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', GCPb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma SRCH_adm18  : Stmt2.Adm SRCH := by
  simp only [SRCH, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ASr_adm18  : Stmt2.Adm ASr := by
  simp only [ASr, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', SRCH_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ASB_adm18  : Stmt2.Adm ASB := by
  simp only [ASB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', ASr_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma UNIb_adm18  : Stmt2.Adm UNIb := by
  simp only [UNIb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', ASB_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma UNI_adm18  : Stmt2.Adm UNI := by
  simp only [UNI, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', ASB_adm18, UNIb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma FIND_adm18  : Stmt2.Adm FIND := by
  simp only [FIND, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CELL_adm18  : Stmt2.Adm CELL := by
  simp only [CELL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', FIND_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ROW_adm18  : Stmt2.Adm ROW := by
  simp only [ROW, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', CELL_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LTBb_adm18  : Stmt2.Adm LTBb := by
  simp only [LTBb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', ROW_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LTB_adm18  : Stmt2.Adm LTB := by
  simp only [LTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', ROW_adm18, LTBb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MULb_adm18 (d a : ℕ) : Stmt2.Adm (MULb d a) := by
  simp only [MULb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma REG_adm18  : Stmt2.Adm REG := by
  simp only [REG, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', MULb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma NEG_adm18  : Stmt2.Adm NEG := by
  simp only [NEG, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSu_adm18  : Stmt2.Adm CSu := by
  simp only [CSu, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', NEG_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSj_adm18  : Stmt2.Adm CSj := by
  simp only [CSj, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', CSu_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSi_adm18  : Stmt2.Adm CSi := by
  simp only [CSi, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', CSj_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSB_adm18  : Stmt2.Adm CSB := by
  simp only [CSB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', CSi_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma SGj_adm18  : Stmt2.Adm SGj := by
  simp only [SGj, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TGSGi_adm18  : Stmt2.Adm TGSGi := by
  simp only [TGSGi, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', SGj_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TGSGw_adm18  : Stmt2.Adm TGSGw := by
  simp only [TGSGw, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', TGSGi_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TGSG_adm18  : Stmt2.Adm TGSG := by
  simp only [TGSG, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', TGSGw_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RU_adm18  : Stmt2.Adm RU := by
  simp only [RU, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RV_adm18  : Stmt2.Adm RV := by
  simp only [RV, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', RU_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RT_adm18  : Stmt2.Adm RT := by
  simp only [RT, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', RV_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RBL.ZRO2_adm18  : Stmt2.Adm RBL.ZRO2 := by
  simp only [RBL.ZRO2, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RBL_adm18  : Stmt2.Adm RBL := by
  simp only [RBL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', RT_adm18, RBL.ZRO2_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TTc_adm18  : Stmt2.Adm TTc := by
  simp only [TTc, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PHS_adm18  : Stmt2.Adm PHS := by
  simp only [PHS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ST2_adm18 (f : ℕ) : Stmt2.Adm (ST2 f) := by
  simp only [ST2, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TTv_adm18  : Stmt2.Adm TTv := by
  simp only [TTv, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', TTc_adm18, PHS_adm18, ST2_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TTB_adm18  : Stmt2.Adm TTB := by
  simp only [TTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', TTv_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CFa_adm18  : Stmt2.Adm CFa := by
  simp only [CFa, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CFB_adm18  : Stmt2.Adm CFB := by
  simp only [CFB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', CFa_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma clrA18_adm18  : Stmt2.Adm clrA18 := by
  simp only [clrA18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMinit_adm18  : Stmt2.Adm TMinit := by
  simp only [TMinit, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', clrA18_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma momBody_adm18  : Stmt2.Adm momBody := by
  simp only [momBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma momLoop_adm18  : Stmt2.Adm momLoop := by
  simp only [momLoop, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', momBody_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma storeMom_adm18  : Stmt2.Adm storeMom := by
  simp only [storeMom, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma updI_adm18  : Stmt2.Adm updI := by
  simp only [updI, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma updV_adm18  : Stmt2.Adm updV := by
  simp only [updV, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', updI_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma updLoop_adm18  : Stmt2.Adm updLoop := by
  simp only [updLoop, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', updV_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma swapK_adm18  : Stmt2.Adm swapK := by
  simp only [swapK, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma fUpd_adm18  : Stmt2.Adm fUpd := by
  simp only [fUpd, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma jBodyT_adm18  : Stmt2.Adm jBodyT := by
  simp only [jBodyT, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', momLoop_adm18, storeMom_adm18, updLoop_adm18, swapK_adm18, fUpd_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMmain_adm18  : Stmt2.Adm TMmain := by
  simp only [TMmain, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', jBodyT_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma qInner_adm18  : Stmt2.Adm qInner := by
  simp only [qInner, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma qBody_adm18  : Stmt2.Adm qBody := by
  simp only [qBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', qInner_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMq_adm18  : Stmt2.Adm TMq := by
  simp only [TMq, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', qBody_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TM_adm18  : Stmt2.Adm TM := by
  simp only [TM, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', TMinit_adm18, TMmain_adm18, TMq_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CCa_adm18  : Stmt2.Adm CCa := by
  simp only [CCa, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMctx_adm18  : Stmt2.Adm TMctx := by
  simp only [TMctx, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MOBy_adm18  : Stmt2.Adm MOBy := by
  simp only [MOBy, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', TM_adm18, CCa_adm18, TMctx_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MOB_adm18  : Stmt2.Adm MOB := by
  simp only [MOB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', MOBy_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POWb_adm18  : Stmt2.Adm POWb := by
  simp only [POWb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POW_adm18  : Stmt2.Adm POW := by
  simp only [POW, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', POWb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INCc_adm18  : Stmt2.Adm INCc := by
  simp only [INCc, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INCrow_adm18  : Stmt2.Adm INCrow := by
  simp only [INCrow, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', INCc_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ZROb_adm18  : Stmt2.Adm ZROb := by
  simp only [ZROb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma BTB_adm18  : Stmt2.Adm BTB := by
  simp only [BTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', INCrow_adm18, ZROb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POWBTB_adm18  : Stmt2.Adm POWBTB := by
  simp only [POWBTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', POW_adm18, BTB_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LEAF2_adm18  : Stmt2.Adm LEAF2 := by
  simp only [LEAF2, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', UNI_adm18, LTB_adm18, REG_adm18, CSB_adm18, TGSG_adm18, RBL_adm18, TTB_adm18, CFB_adm18, MOB_adm18, POWBTB_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CPYb_adm18  : Stmt2.Adm CPYb := by
  simp only [CPYb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LEAFC_adm18  : Stmt2.Adm LEAFC := by
  simp only [LEAFC, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', LEAF2_adm18, CPYb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INCEXC_adm18  : Stmt2.Adm INCEXC := by
  simp only [INCEXC, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', NEWL_adm18, GCP_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma STEP_adm18  : Stmt2.Adm STEP := by
  simp only [STEP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', LEAFC_adm18, INCEXC_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma DFS_adm18  : Stmt2.Adm DFS := by
  simp only [DFS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', NEWL_adm18, GCP_adm18, STEP_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POW4_adm18  : Stmt2.Adm POW4 := by
  simp only [POW4, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RDFS_adm18  : Stmt2.Adm RDFS := by
  simp only [RDFS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', DFS_adm18, POW4_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RB1R_adm18  : Stmt2.Adm RB1R := by
  simp only [RB1R, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', RDFS_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RL_adm18  : Stmt2.Adm RL := by
  simp only [RL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', RB1R_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CPFb_adm18  : Stmt2.Adm CPFb := by
  simp only [CPFb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CPF_adm18  : Stmt2.Adm CPF := by
  simp only [CPF, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', CPFb_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LOADP_adm18  : Stmt2.Adm LOADP := by
  simp only [LOADP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ROUND18_adm18  : Stmt2.Adm ROUND18 := by
  simp only [ROUND18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', IDX_adm18, RL_adm18, CPF_adm18, LOADP_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma zBody_adm18  : Stmt2.Adm zBody := by
  simp only [zBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ZINV_adm18  : Stmt2.Adm ZINV := by
  simp only [ZINV, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', zBody_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma prl_adm18 (d p : ℕ) : Stmt2.Adm (prl d p) := by
  simp only [prl, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MULP_adm18 (d a b c : ℕ) : Stmt2.Adm (MULP d a b c) := by
  simp only [MULP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma dbl18_adm18  : Stmt2.Adm dbl18 := by
  simp only [dbl18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma mBody_adm18  : Stmt2.Adm mBody := by
  simp only [mBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POW2b_adm18  : Stmt2.Adm POW2b := by
  simp only [POW2b, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PARAM18_adm18 (k : ℕ) : Stmt2.Adm (PARAM18 k) := by
  simp only [PARAM18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18', prl_adm18, MULP_adm18, dbl18_adm18, mBody_adm18, POW2b_adm18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PRE18a_adm18  : Stmt2.Adm PRE18a := by
  simp only [PRE18a, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PRE18b_adm18 (k : ℕ) : Stmt2.Adm (PRE18b k) := by
  simp only [PRE18b, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.Adm, AdmI, and_self, and_true, true_and, exQ_zero, exQ_one, exQ_neg, exQ_ofNat, exQ_div, exQ_inv, exQ_k18']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INIT18_adm18 (k : ℕ) : Stmt2.Adm (INIT18 k) := by
  simp only [INIT18, sq, Stmt2.Adm]; exact ⟨INIT13_adm, ZINV_adm18, PARAM18_adm18 k⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem admissible_prog18 (k : ℕ) : Admissible (prog18 k) := by
  intro op hop
  show AdmI op
  rw [prog18_eq, tail18_eq] at hop
  simp only [List.mem_append] at hop
  rcases hop with h1 | (((((((((h2 | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11)
  · unfold M18 at h1
    rcases List.mem_or_eq_of_mem_set h1 with h | h
    · rcases List.mem_or_eq_of_mem_set h with h | h
      · exact admissible_prog55 k op h
      · subst h; trivial
    · subst h; trivial
  · exact Stmt2.adm_comp PRE18a PRE18a_adm18 _ op h2
  · simp only [t2, List.mem_singleton] at h3; subst h3; trivial
  · exact Stmt2.adm_comp (PRE18b k) (PRE18b_adm18 k) _ op h4
  · simp only [t4, List.mem_singleton] at h5; subst h5; trivial
  · simp only [t5, List.mem_cons, List.mem_nil_iff, or_false] at h6; rcases h6 with h | h <;> subst h <;> trivial
  · exact Stmt2.adm_comp (INIT18 k) (INIT18_adm18 k) _ op h7
  · simp only [t7, List.mem_singleton] at h8; subst h8; trivial
  · exact Stmt2.adm_comp ROUND18 ROUND18_adm18 _ op h9
  · exact Stmt2.adm_comp UPD13 UPD13_adm _ op h10
  · simp only [t10, List.mem_cons, List.mem_nil_iff, or_false] at h11
    rcases h11 with h | h | h <;> subst h <;> trivial
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (k : ℕ),
    Admissible (prog18 k) :=
  @LindbladStructLearn.Mach.B.admissible_prog18
end LindbladStructLearn.Mach.B
