-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.Canon.canonGauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:24:35.214626+00:00
-- url     : https://prove2.me/submissions/e3c5169c-3a85-4e00-ba9f-64811da14c24

import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_11.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_PderivSecondEvFirstPointEqZero
import Definitions.hex_94.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofComm
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_57.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonB
import Theorems.hex_6c.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_ac_gen
import Theorems.hex_f8.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_gauge_add
import Theorems.hex_05.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_eq_ev
import Theorems.hex_c2.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_59.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_ac_val
import Theorems.hex_0a.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_op_val
import Theorems.hex_f9.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_sq_op
import Theorems.hex_8b.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_gen_val
import Theorems.hex_d4.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_map_eval_two
import Theorems.hex_9b.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_map_eval_three
import Theorems.hex_90.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_mq_gen
import Theorems.hex_51.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_mq_zero
import Theorems.hex_fa.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_mq_op
import Theorems.hex_3c.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_mq_ac
import Theorems.hex_66.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_sum_eq_of_exp
import Theorems.hex_23.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_exists_lg
import Theorems.hex_b8.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtThreePoints_genericPoints
import Theorems.hex_17.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_genericPoints
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_36.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_zeroFam
import Theorems.hex_55.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_logSt
import Theorems.hex_1a.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_add_at
import Theorems.hex_f7.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_cc_ev
import Theorems.hex_90.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_formal_exp_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.Canon
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf
variable {k : Type} [CommRing k] {d n l : ℕ}
variable [Algebra ℚ k]
set_option maxHeartbeats 2000000
namespace ReciprocityTheory.ChartRestriction.G.TB.Canon
theorem _root_.solution : CanonGaugeSt := by
  intro R _ d O _ _ _ _ _ k _ _ _ B
  let φ := algebraMap R k
  let F₀ : Q R d 2 := ⟨B.G.F, B.G.const⟩
  let A₀ : O → Q R d 1 := fun a => ⟨B.A.act a, B.A.const a⟩
  let F := mq φ F₀
  let A : O → Q k d 1 := fun a => mq φ (A₀ a)
  obtain ⟨l₀, l0, l1, ladd⟩ := logSt k d (WickVanishing.Nab.lawK k B)
  obtain ⟨e₀, ⟨e0, -, el, le⟩, -⟩ := WickVanishing.formal_exp_law k d (WickVanishing.Nab.lawK k B) l₀ l0 l1 ladd
  let lg : Q k d 1 := ⟨l₀, l0⟩
  let ex : Q k d 1 := ⟨e₀, e0⟩
  have acac : ∀ (S T : Q k d 1) {n} (u : Q k d n), ac S (ac T u) = ac (ac S T) u := fun S T n u => by
    rw [ac.eq_def (ac S T), sq_ac]; rfl
  have hel : ∀ {n} (u : Q k d n), ac ex (ac lg u) = u := fun u => by
    rw [acac, show ac ex lg = gen 0 from Subtype.ext ((ac_val _ _).trans el), ac_gen]
  have hle : ∀ {n} (u : Q k d n), ac lg (ac ex u) = u := fun u => by
    rw [acac, show ac lg ex = gen 0 from Subtype.ext ((ac_val _ _).trans le), ac_gen]
  have hl : ∀ {n} (u v : Q k d n), ac lg (op F u v) = ac lg u + ac lg v := fun u v => Subtype.ext (by
    rw [ac_val, op_val]
    exact (WickVanishing.add_at (WickVanishing.Nab.lawK k B) l₀ ladd u.1 v.1 u.2 v.2).trans (congrArg₂ (· + ·) (ac_val lg u).symm (ac_val lg v).symm))
  have he : ∀ {n} (u v : Q k d n), ac ex (u + v) = op F (ac ex u) (ac ex v) := fun u v => by
    rw [← hel (op F _ _), hl, hle, hle]
  have l00 : ∀ {n} (S : Q k d 1), ac S (0 : Q k d n) = 0 := fun {n} S => Subtype.ext (funext fun i => by
    have e := ev_zeroFam (n := n) (S.1 i)
    rw [S.2 i, map_zero] at e
    exact ((sb_apply _ _).trans (congrArg (ev · (S.1 i)) (funext fun j => by fin_cases j; rfl))).trans e)
  have tr : ∀ {n l} (b : Fin n → Q k d l) {x y : PS R n d}, x = y → sb b (MvPowerSeries.map φ x) = sb b (MvPowerSeries.map φ y) :=
    fun b _ _ h => by rw [h]
  have trq : ∀ {n l} (b : Fin n → Q k d l) {x y : Q R d n}, x = y → sq b (mq φ x) = sq b (mq φ y) := fun b _ _ h => by rw [h]
  have cc : ∀ {m} (f : PS R m d) (a : Fin m → Q R d (m - 1)), sb a f = 1 → constantCoeff (MvPowerSeries.map φ f) = 1 :=
    fun f a h => by rw [constantCoeff_map, ← cc_ev (czQ a), ← sb_apply, h, map_one, map_one]
  have x₁ : E3 B.ph1 (0 : Q R d 2) (gen 0) (gen 1) = 1 := (formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleLeft_zero_fst
  have x₂ : E3 B.ph1 (gen 0 : Q R d 2) (gen 1) 0 = 1 := (formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleLeft_zero_thd
  have x₃ : E3 B.ph2 (gen 0 : Q R d 2) 0 (gen 1) = 1 := (formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleRight_zero_snd
  obtain ⟨p, hp, vp⟩ := exists_lg _ (cc B.ph1 _ x₁)
  obtain ⟨q, hq, vq⟩ := exists_lg _ (cc B.ph2 _ x₃)
  obtain ⟨s, hs, vs⟩ := exists_lg _ (cc B.sy ![0, gen 0] ((formalSeriesValueAtTwoPoints_eq_ev _ _ _).trans B.symmetry_zero_fst))
  choose ad had vad using fun a => exists_lg _ (cc (B.ad a) ![0, gen 0] ((formalSeriesValueAtTwoPoints_eq_ev _ _ _).trans (B.adjoint_zero_fst a)))
  have cp : ∀ {n} (u v w : Q k d n), constantCoeff (E3 p u v w) = 0 := fun u v w => (vp _).1
  have cq : ∀ {n} (u v w : Q k d n), constantCoeff (E3 q u v w) = 0 := fun u v w => (vq _).1
  have cs : ∀ {n} (u v : Q k d n), constantCoeff (E2 s u v) = 0 := fun u v => (vs _).1
  have ca : ∀ a {n} (u v : Q k d n), constantCoeff (E2 (ad a) u v) = 0 := fun a n u v => (vad a _).1
  have ep : ∀ {n} (u v w : Q k d n), FB.expS k (E3 p u v w) = E3 (MvPowerSeries.map φ B.ph1) u v w := fun u v w => (vp _).2
  have eq : ∀ {n} (u v w : Q k d n), FB.expS k (E3 q u v w) = E3 (MvPowerSeries.map φ B.ph2) u v w := fun u v w => (vq _).2
  have es : ∀ {n} (u v : Q k d n), FB.expS k (E2 s u v) = E2 (MvPowerSeries.map φ B.sy) u v := fun u v => (vs _).2
  have ea : ∀ a {n} (u v : Q k d n), FB.expS k (E2 (ad a) u v) = E2 (MvPowerSeries.map φ (B.ad a)) u v :=
    fun a n u v => (vad a _).2
  have ax : ∀ a {n} (u : Q k d n), ac ex (ac (ac lg (ac (A a) ex)) u) = ac (A a) (ac ex u) := fun a n u => by
    rw [← acac, hel, ← acac]
  have E3x : ∀ (f : PS k 3 d) {n} (u v w : Q k d n), E3 (E3 f (ac ex (gen 0)) (ac ex (gen 1)) (ac ex (gen 2))) u v w =
      E3 f (ac ex u) (ac ex v) (ac ex w) := fun f n u v w => by rw [E3, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_ac, sq_ac, sq_gen, sq_gen, sq_gen]; rfl
  have E2x : ∀ (f : PS k 2 d) (S : Q k d 1) {n} (u v : Q k d n), E2 (E2 f (ac S (gen 0)) (ac S (gen 1))) u v =
      E2 f (ac S u) (ac S v) := fun f S n u v => by rw [eval_two_eval_two, sq_ac, sq_ac, sq_gen, sq_gen]; rfl
  obtain ⟨H, z₀, z₁, r₁, r₂, r₃, r₄⟩ := gauge_add (fun a => ac lg (ac (A a) ex))
    (fun a n u v => by
      have h := trq ![ac ex u, ac ex v] (show ac (A₀ a) (op F₀ (gen 0) (gen 1)) = op F₀ (ac (A₀ a) (gen 0)) (ac (A₀ a) (gen 1))
        from Subtype.ext (by simpa only [ac_val, op_val, gen_val] using B.A.hom a))
      simp only [mq_ac, mq_op, mq_gen, sq_ac, sq_op, sq_gen] at h
      simp only [← acac]
      rw [he, ← hl]; exact congrArg _ h)
    (fun a b n u => by
      have h := trq ![ac ex u] (show A₀ (a + b) = op F₀ (A₀ a) (A₀ b) from Subtype.ext ((B.A.add_act a b).trans (op_val F₀ (A₀ a) (A₀ b)).symm))
      simp only [mq_op, sq_op] at h
      simp only [← acac]
      rw [← hl]; exact congrArg _ h)
    (fun a b n u => by
      have h := trq ![ac ex u] (show A₀ (a * b) = ac (A₀ a) (A₀ b) from Subtype.ext ((B.A.mul_act a b).trans (ac_val (A₀ a) (A₀ b)).symm))
      simp only [mq_ac, sq_ac] at h
      simp only [← acac]
      rw [hel]; exact congrArg _ h)
    (fun u => by
      have h : A 1 = gen 0 := (congrArg (mq φ) (show A₀ 1 = gen 0 from Subtype.ext B.A.one_act)).trans (mq_gen φ 0)
      rw [h, ac_gen, ← acac, hle])
    (E3 p (ac ex (gen 0)) (ac ex (gen 1)) (ac ex (gen 2))) (E3 q (ac ex (gen 0)) (ac ex (gen 1)) (ac ex (gen 2)))
    (E2 s (ac ex (gen 0)) (ac ex (gen 1))) (fun a => E2 (ad a) (ac ex (gen 0)) (ac ex (gen 1)))
    (fun y w => by
      have h := tr ![ac ex y, ac ex w] (show E3 B.ph1 (0 : Q R d 2) (gen 0) (gen 1) = 1 from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val, ZeroMemClass.coe_zero] using B.cocycleLeft_zero_fst)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p 0 (ac ex y) (ac ex w)] [] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x y => by
      have h := tr ![ac ex x, ac ex y] (show E3 B.ph1 (gen 0 : Q R d 2) (gen 1) 0 = 1 from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val, ZeroMemClass.coe_zero] using B.cocycleLeft_zero_thd)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p (ac ex x) (ac ex y) 0] [] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x w => by
      have h := tr ![ac ex x, ac ex w] (show E3 B.ph2 (gen 0 : Q R d 2) 0 (gen 1) = 1 from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val, ZeroMemClass.coe_zero] using B.cocycleRight_zero_snd)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 q (ac ex x) 0 (ac ex w)] [] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x y w => by
      have h := tr ![ac ex x, ac ex y, ac ex w] (show E3 B.ph1 (gen 0 : Q R d 3) (gen 1) (gen 2) = E3 B.ph1 (gen 1) (gen 0) (gen 2) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((formalSeriesValueAtThreePoints_eq_ev B.ph1 (gen 0) (gen 1) (gen 2)).symm.trans ((formalSeriesValueAtThreePoints_genericPoints _).trans B.cocycleLeft_comm.symm)))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p (ac ex x) (ac ex y) (ac ex w)] [E3 p (ac ex y) (ac ex x) (ac ex w)] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x y w => by
      have h := tr ![ac ex x, ac ex y, ac ex w] (show E3 B.ph2 (gen 0 : Q R d 3) (gen 1) (gen 2) = E3 B.ph2 (gen 0) (gen 2) (gen 1) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((formalSeriesValueAtThreePoints_eq_ev B.ph2 (gen 0) (gen 1) (gen 2)).symm.trans ((formalSeriesValueAtThreePoints_genericPoints _).trans B.cocycleRight_comm.symm)))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 q (ac ex x) (ac ex y) (ac ex w)] [E3 q (ac ex x) (ac ex w) (ac ex y)] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x y t w => by
      have h := tr ![ac ex x, ac ex y, ac ex t, ac ex w] (show E3 B.ph1 (gen 0 : Q R d 4) (gen 1) (gen 3) * E3 B.ph1 (op F₀ (gen 0) (gen 1)) (gen 2) (gen 3) = E3 B.ph1 (gen 1) (gen 2) (gen 3) * E3 B.ph1 (gen 0) (op F₀ (gen 1) (gen 2)) (gen 3) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val, ZeroMemClass.coe_zero] using B.cocycleLeft_assoc)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p (ac ex x) (ac ex y) (ac ex w), E3 p (op F (ac ex x) (ac ex y)) (ac ex t) (ac ex w)] [E3 p (ac ex y) (ac ex t) (ac ex w), E3 p (ac ex x) (op F (ac ex y) (ac ex t)) (ac ex w)] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x y t w => by
      have h := tr ![ac ex x, ac ex y, ac ex t, ac ex w] (show E3 B.ph2 (gen 0 : Q R d 4) (gen 1) (gen 2) * E3 B.ph2 (gen 0) (op F₀ (gen 1) (gen 2)) (gen 3) = E3 B.ph2 (gen 0) (gen 2) (gen 3) * E3 B.ph2 (gen 0) (gen 1) (op F₀ (gen 2) (gen 3)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val, ZeroMemClass.coe_zero] using B.cocycleRight_assoc)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 q (ac ex x) (ac ex y) (ac ex t), E3 q (ac ex x) (op F (ac ex y) (ac ex t)) (ac ex w)] [E3 q (ac ex x) (ac ex t) (ac ex w), E3 q (ac ex x) (ac ex y) (op F (ac ex t) (ac ex w))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x y v w => by
      have h := tr ![ac ex x, ac ex y, ac ex v, ac ex w] (show E3 B.ph1 (gen 0 : Q R d 4) (gen 1) (gen 2) * E3 B.ph1 (gen 0) (gen 1) (gen 3) * E3 B.ph2 (op F₀ (gen 0) (gen 1)) (gen 2) (gen 3) = E3 B.ph2 (gen 0) (gen 2) (gen 3) * E3 B.ph2 (gen 1) (gen 2) (gen 3) * E3 B.ph1 (gen 0) (gen 1) (op F₀ (gen 2) (gen 3)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using B.interchange)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p (ac ex x) (ac ex y) (ac ex v), E3 p (ac ex x) (ac ex y) (ac ex w), E3 q (op F (ac ex x) (ac ex y)) (ac ex v) (ac ex w)] [E3 q (ac ex x) (ac ex v) (ac ex w), E3 q (ac ex y) (ac ex v) (ac ex w), E3 p (ac ex x) (ac ex y) (op F (ac ex v) (ac ex w))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x v => by
      have h := tr ![ac ex x, ac ex v] (show E2 B.sy (gen 0 : Q R d 2) (gen 1) * E2 B.sy (gen 1) (gen 0) = 1 from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((congrArg₂ (· * ·) (formalSeriesValueAtTwoPoints_genericPoints B.sy) rfl).trans B.sy_inv))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E2 s (ac ex x) (ac ex v), E2 s (ac ex v) (ac ex x)] [] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun x v w => by
      have h := tr ![ac ex x, ac ex v, ac ex w] (show E3 B.ph2 (gen 0 : Q R d 3) (gen 1) (gen 2) * E2 B.sy (gen 0) (gen 1) * E2 B.sy (gen 0) (gen 2) = E2 B.sy (gen 0) (op F₀ (gen 1) (gen 2)) * E3 B.ph1 (gen 1) (gen 2) (gen 0) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((congrArg (· * _ * _) (formalSeriesValueAtThreePoints_genericPoints B.ph2)).trans B.sy_law))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 q (ac ex x) (ac ex v) (ac ex w), E2 s (ac ex x) (ac ex v), E2 s (ac ex x) (ac ex w)] [E2 s (ac ex x) (op F (ac ex v) (ac ex w)), E3 p (ac ex v) (ac ex w) (ac ex x)] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun a n x y v => by
      have h := tr ![ac ex x, ac ex y, ac ex v] (show E3 B.ph1 (ac (A₀ a) (gen 0 : Q R d 3)) (ac (A₀ a) (gen 1)) (gen 2) * E2 (B.ad a) (op F₀ (gen 0) (gen 1)) (gen 2) = E2 (B.ad a) (gen 0) (gen 2) * E2 (B.ad a) (gen 1) (gen 2) * E3 B.ph1 (gen 0) (gen 1) (ac (A₀ (star a)) (gen 2)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using B.adjoint_compat_left a)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p (ac (A a) (ac ex x)) (ac (A a) (ac ex y)) (ac ex v), E2 (ad a) (op F (ac ex x) (ac ex y)) (ac ex v)] [E2 (ad a) (ac ex x) (ac ex v), E2 (ad a) (ac ex y) (ac ex v), E3 p (ac ex x) (ac ex y) (ac (A (star a)) (ac ex v))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun a n x v w => by
      have h := tr ![ac ex x, ac ex v, ac ex w] (show E3 B.ph2 (ac (A₀ a) (gen 0 : Q R d 3)) (gen 1) (gen 2) * E2 (B.ad a) (gen 0) (op F₀ (gen 1) (gen 2)) = E2 (B.ad a) (gen 0) (gen 1) * E2 (B.ad a) (gen 0) (gen 2) * E3 B.ph2 (gen 0) (ac (A₀ (star a)) (gen 1)) (ac (A₀ (star a)) (gen 2)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using B.adjoint_compat_right a)
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 q (ac (A a) (ac ex x)) (ac ex v) (ac ex w), E2 (ad a) (ac ex x) (op F (ac ex v) (ac ex w))] [E2 (ad a) (ac ex x) (ac ex v), E2 (ad a) (ac ex x) (ac ex w), E3 q (ac ex x) (ac (A (star a)) (ac ex v)) (ac (A (star a)) (ac ex w))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun a b n x v => by
      have h := tr ![ac ex x, ac ex v] (show E2 (B.ad (a * b)) (gen 0 : Q R d 2) (gen 1) = E2 (B.ad a) (ac (A₀ b) (gen 0)) (gen 1) * E2 (B.ad b) (gen 0) (ac (A₀ (star a)) (gen 1)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((formalSeriesValueAtTwoPoints_genericPoints (B.ad (a * b))).trans (B.ad_mul a b)))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E2 (ad (a * b)) (ac ex x) (ac ex v)] [E2 (ad a) (ac (A b) (ac ex x)) (ac ex v), E2 (ad b) (ac ex x) (ac (A (star a)) (ac ex v))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun a b n x v => by
      have h := tr ![ac ex x, ac ex v] (show E3 B.ph1 (ac (A₀ a) (gen 0 : Q R d 2)) (ac (A₀ b) (gen 0)) (gen 1) * E2 (B.ad (a + b)) (gen 0) (gen 1) = E2 (B.ad a) (gen 0) (gen 1) * E2 (B.ad b) (gen 0) (gen 1) * E3 B.ph2 (gen 0) (ac (A₀ (star a)) (gen 1)) (ac (A₀ (star b)) (gen 1)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((congrArg (_ * ·) (formalSeriesValueAtTwoPoints_genericPoints (B.ad (a + b)))).trans ((B.ad_add a b).trans (congrArg₂ (· * · * _) (formalSeriesValueAtTwoPoints_genericPoints (B.ad a)).symm (formalSeriesValueAtTwoPoints_genericPoints (B.ad b)).symm))))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E3 p (ac (A a) (ac ex x)) (ac (A b) (ac ex x)) (ac ex v), E2 (ad (a + b)) (ac ex x) (ac ex v)] [E2 (ad a) (ac ex x) (ac ex v), E2 (ad b) (ac ex x) (ac ex v), E3 q (ac ex x) (ac (A (star a)) (ac ex v)) (ac (A (star b)) (ac ex v))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
    (fun a n x v => by
      have h := tr ![ac ex x, ac ex v] (show E2 (B.ad a) (gen 0 : Q R d 2) (gen 1) * E2 (B.ad (star a)) (gen 1) (gen 0) * E2 B.sy (ac (A₀ a) (gen 0)) (gen 1) = E2 B.sy (gen 0) (ac (A₀ (star a)) (gen 1)) from by
        simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, ac_val, op_val, gen_val] using ((congrArg (· * _ * _) (formalSeriesValueAtTwoPoints_genericPoints (B.ad a))).trans (B.ad_sy a)))
      simp only [map_mul, map_one, map_eval_two, map_eval_three, mq_ac, mq_op, mq_gen, mq_zero, formalPointSubstitutionSeries_valueAtTwoPoints, formalPointSubstitutionSeries_valueAtThreePoints, sq_ac, sq_op, sq_gen, map_zero,
        Matrix.cons_val] at h
      have := sum_eq_of_exp [E2 (ad a) (ac ex x) (ac ex v), E2 (ad (star a)) (ac ex v) (ac ex x), E2 s (ac (A a) (ac ex x)) (ac ex v)] [E2 s (ac ex x) (ac (A (star a)) (ac ex v))] (by simp [cp, cq, cs, ca]) (by simp [cp, cq, cs, ca])
        (by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ep, eq, es, ea, mul_assoc] using h)
      simpa only [E3x, E2x, he, ax, l00, List.sum_cons, List.sum_nil, add_zero, add_assoc] using this)
  obtain ⟨h, back⟩ : ∃ h : PS k 2 d, ∀ {n} (u v : Q k d n), E2 H (ac lg u) (ac lg v) = ev ![u.1, v.1] h :=
    ⟨E2 H (ac lg (gen 0)) (ac lg (gen 1)), fun u v => (E2x H lg u v).symm.trans (formalSeriesValueAtTwoPoints_eq_ev _ u v)⟩
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, fun a => ?_⟩
  · exact (back 0 (gen 0)).symm.trans (by rw [l00, z₀])
  · exact (back (gen 0) 0).symm.trans (by rw [l00, z₁])
  · have := r₁ (ac lg (gen 0 : Q k d 3)) (ac lg (gen 1)) (ac lg (gen 2))
    rw [E3x, hel, hel, hel, formalSeriesValueAtThreePoints_genericPoints, ← hl, back, back, back, op_val] at this
    exact hp.symm.trans (congrArg _ this)
  · have := r₂ (ac lg (gen 0 : Q k d 3)) (ac lg (gen 1)) (ac lg (gen 2))
    rw [E3x, hel, hel, hel, formalSeriesValueAtThreePoints_genericPoints, ← hl, back, back, back, op_val] at this
    exact hq.symm.trans (congrArg _ this)
  · have := r₃ (ac lg (gen 0 : Q k d 2)) (ac lg (gen 1))
    rw [E2x, hel, hel, formalSeriesValueAtTwoPoints_genericPoints, back, back, ← formalSeriesValueAtTwoPoints_eq_ev h (gen 0) (gen 1), formalSeriesValueAtTwoPoints_genericPoints] at this
    exact hs.symm.trans (congrArg _ this)
  · have := r₄ a (ac lg (gen 0 : Q k d 2)) (ac lg (gen 1))
    have w : ∀ b (u : Q k d 2), ac (ac lg (ac (A b) ex)) (ac lg u) = ac lg (ac (A b) u) := fun b u => by
      rw [← acac, ← acac, hel]
    rw [E2x, hel, hel, formalSeriesValueAtTwoPoints_genericPoints, w, w, back, back, ac_val, ac_val] at this
    exact (had a).symm.trans (congrArg _ this)
end ReciprocityTheory.ChartRestriction.G.TB.Canon
