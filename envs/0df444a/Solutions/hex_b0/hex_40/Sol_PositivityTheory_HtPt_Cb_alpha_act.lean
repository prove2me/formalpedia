-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.alpha_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:40:47.426145+00:00
-- url     : https://prove2.me/submissions/90e3ac8e-436d-4dc1-9bdd-c93a14fd8dbe

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
import Theorems.hex_46.hex_2c.Thm_PositivityTheory_HtPt_Cb_coeff_Lz
import Theorems.hex_58.hex_1b.Thm_PositivityTheory_HtPt_Cb_Lz_mul
import Theorems.hex_09.hex_3b.Thm_PositivityTheory_HtPt_Cb_Lz_fst
import Theorems.hex_f8.hex_b0.Thm_PositivityTheory_HtPt_Cb_Lz_snd
import Theorems.hex_ee.hex_0e.Thm_PositivityTheory_HtPt_Cb_ev_ev_pow
import Theorems.hex_16.hex_b8.Thm_PositivityTheory_HtPt_Cb_act_comm
import Theorems.hex_b2.hex_5e.Thm_PositivityTheory_HtPt_Cb_ccev
import Theorems.hex_b5.hex_2b.Thm_PositivityTheory_HtPt_Cb_coeff_ev_pow_one
import Theorems.hex_71.hex_22.Thm_PositivityTheory_HtPt_Cb_coeff_lin_ev
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_d0.hex_05.Thm_PositivityTheory_HtPt_Cb_d_act_p
import Theorems.hex_89.hex_c1.Thm_PositivityTheory_HtPt_Cb_d_pow_p
import Theorems.hex_8b.hex_56.Thm_PositivityTheory_HtPt_Cb_dpt
import Theorems.hex_4c.hex_53.Thm_PositivityTheory_HtPt_Cb_ep_one
import Theorems.hex_9a.hex_10.Thm_PositivityTheory_HtPt_Cb_ep_ptPow
import Theorems.hex_52.hex_84.Thm_PositivityTheory_HtPt_Cb_first_power_adjoint
import Theorems.hex_6b.hex_09.Thm_PositivityTheory_HtPt_Cb_first_power_char_p
import Theorems.hex_c6.hex_57.Thm_PositivityTheory_HtPt_Cb_first_power_eq_prod_at
import Theorems.hex_71.hex_80.Thm_PositivityTheory_HtPt_Cb_germCompOne_identityPoint_left
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_9b.hex_a9.Thm_PositivityTheory_HtPt_Cb_series_in_p
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply


section
noncomputable section
namespace PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
section
variable {R : Type} [CommRing R] {d : ℕ}
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]
end
private theorem coeff_single_prime_ev_of_Z {R : Type} [CommRing R] {d : ℕ} (p : ℕ) [Fact p.Prime] [CharP R p]
    {φ : Pt R 1 d} (hφ : Z φ) (F : PS R 1 d) (i : Fin d) :
    coeff (Finsupp.single ((0 : Fin 1), i) p) (ev ![φ] (ev (n := 1) ![ptPow R d p 0] F)) =
      ∑ c, coeff (Finsupp.single ((0 : Fin 1), c) 1) F * lin φ 1 c i ^ p := by
  have hψ : Z (fun i => MvPowerSeries.map (frobenius R p) (φ i)) := by
    intro i
    simp [hφ i]
  rw [ev_ev_pow p hφ, coeff_ev_pow_one, coeff_lin_ev hψ]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [lin, coeff_map, frobenius_def]
private theorem exists_act_prime_eq_comp1_ptPow {R : Type} [CommRing R] {d : ℕ} (p : ℕ) [Fact p.Prime] [CharP R p]
    {O : Type} [CommRing O] [StarRing O] (B : FB R d O) :
    ∃ h : Pt R 1 d, Z h ∧ B.A.act (p : O) = comp1 h (ptPow R d p 0) ∧
      ∀ c i, lin h 1 c i = hw B p c i := by
  have key : ∀ c, ∃ g : PS R 1 d, B.A.act (p : O) c = ev ![ptPow R d p 0] g := fun c =>
    (series_in_p R p d).1 _ (fun j => d_act_p p B.A c j)
  choose h hh using key
  have hq : ZZ (n := 1) ![ptPow R d p 0] := ZZ_cons (Z_ptPow p 0) ZZ_nil
  refine ⟨h, ?_, ?_, ?_⟩
  · intro c
    rw [← ccev hq (h c), ← hh c]
    exact B.A.const _ c
  · funext c
    exact hh c
  · intro c i
    show coeff _ (h c) = coeff _ (B.A.act (p : O) c)
    rw [hh c, coeff_ev_pow_one]
private theorem ev_comp1_ptPow_eq_ev {R : Type} [CommRing R] {d : ℕ} (p : ℕ) [Fact p.Prime]
    (h : Pt R 1 d) (hh : Z h) (F : PS R 1 d) :
    ev ![comp1 h (ptPow R d p 0)] F = ev (n := 1) ![ptPow R d p 0] (ev ![h] F) := by
  have hq : ZZ (n := 1) ![ptPow R d p 0] := ZZ_cons (Z_ptPow p 0) ZZ_nil
  rw [ev1 hq hh, ep_one]
private theorem Lz_ev_ptPow_pt {R : Type} [CommRing R] {d : ℕ} (p : ℕ) [Fact p.Prime] [CharP R p]
    (g : PS R 2 d) (j : Fin d) :
    Lz j (ev ![ptPow R d p 0, pt R d 1] g) = ev (n := 1) ![ptPow R d p 0] (Lz j g) := by
  have hb : ZZ (n := 1) ![pt R d 0, (0 : Pt R 1 d)] := ZZ_cons (Z_pt 0) (ZZ_cons Z_zero ZZ_nil)
  have hq : ZZ (n := 1) ![ptPow R d p 0] := ZZ_cons (Z_ptPow p 0) ZZ_nil
  have hp0 : ∀ c, pderiv R ((1 : Fin 2), j) (ptPow R d p (0 : Fin 2) c) = 0 := fun c =>
    d_pow_p p _ (X ((0 : Fin 2), c))
  simp only [Lz]
  rw [d2 (Z_ptPow p 0) (Z_pt 1)]
  simp only [hp0, dpt, mul_zero, Finset.sum_const_zero, zero_add, Prod.mk.injEq, true_and,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ev2 hb (Z_ptPow p 0) (Z_pt 1), ev2 hq (Z_pt 0) Z_zero, ep_ptPow p hb, ep_pt hb, ep_pt hq,
    ep_zero hq]
  congr 1
private theorem ev_ph1_zero_eq_one {R : Type} [CommRing R] {d n : ℕ} {O : Type} [CommRing O] [StarRing O]
    (B : FB R d O) {x y : Pt R n d} (hx : Z x) (hy : Z y) : ev ![x, y, 0] B.ph1 = 1 := by
  have hxy : ZZ ![x, y] := ZZ_cons hx (ZZ_cons hy ZZ_nil)
  have e := congrArg (ev ![x, y]) B.cocycleLeft_zero_thd
  rw [ev3 hxy (Z_pt 0) (Z_pt 1) Z_zero, ep_pt hxy, ep_pt hxy, ep_zero hxy] at e
  simpa [ev_one] using e
private theorem ev_pow1_zero_eq_one {R : Type} [CommRing R] {d n : ℕ} {O : Type} [CommRing O] [StarRing O]
    (B : FB R d O) {x : Pt R n d} (hx : Z x) (k : ℕ) : ev ![x, 0] (pow1 B k) = 1 := by
  rw [first_power_eq_prod_at B hx Z_zero]
  exact Finset.prod_eq_one fun j _ => ev_ph1_zero_eq_one B (Z_comp1 (Z_act B.A _) hx) hx
private theorem ev_zero_ad_eq_one {R : Type} [CommRing R] {d n : ℕ} {O : Type} [CommRing O] [StarRing O]
    (B : FB R d O) {x : Pt R n d} (hx : Z x) (a : O) : ev ![x, 0] (B.ad a) = 1 := by
  have hx' : ZZ ![x] := ZZ_cons hx ZZ_nil
  have e := congrArg (ev ![x]) (B.adjoint_zero_snd a)
  rw [ev2 hx' (Z_pt 0) Z_zero, ep_pt hx', ep_zero hx'] at e
  simpa [ev_one] using e
private theorem ev_act_Lz_pow1_add_ev_act_prime_Lz_ad {R : Type} [CommRing R] {d : ℕ} (p : ℕ) [Fact p.Prime] [CharP R p]
    {O : Type} [CommRing O] [StarRing O] (B : FB R d O) (a : O) (j : Fin d) :
    ev ![B.A.act a] (Lz j (pow1 B p)) + ev ![B.A.act (p : O)] (Lz j (B.ad a)) =
      ∑ c, Lz c (pow1 B p) * C (lin (B.A.act (star a)) 1 c j) := by
  have hb : ZZ (n := 1) ![pt R d 0, (0 : Pt R 1 d)] := ZZ_cons (Z_pt 0) (ZZ_cons Z_zero ZZ_nil)
  have e := congrArg (Lz j) (first_power_adjoint R d O B a p)
  rw [Lz_mul, Lz_mul, Lz_fst (Z_act B.A a), Lz_fst (Z_act B.A (p : O)),
    Lz_snd (Z_act B.A (star a))] at e
  have e1 : ev (n := 1) ![pt R d 0, 0]
      (ev ![comp1 (B.A.act (p : O)) (pt R d 0), pt R d 1] (B.ad a)) = 1 := by
    rw [ev2 hb (Z_comp1 (Z_act _ _) (Z_pt 0)) (Z_pt 1), ep_comp1 _ hb (Z_pt 0), ep_pt hb, ep_pt hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, germCompOne_identityPoint_left]
    exact ev_zero_ad_eq_one B (Z_act _ _) a
  have e2 : ev (n := 1) ![pt R d 0, 0]
      (ev ![comp1 (B.A.act a) (pt R d 0), pt R d 1] (pow1 B p)) = 1 := by
    rw [ev2 hb (Z_comp1 (Z_act _ _) (Z_pt 0)) (Z_pt 1), ep_comp1 _ hb (Z_pt 0), ep_pt hb, ep_pt hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, germCompOne_identityPoint_left]
    exact ev_pow1_zero_eq_one B (Z_act _ _) p
  have e3 : Lz j (B.ad a ^ p) = 0 := by
    simp only [Lz, d_pow_p, evz hb]
  have e4 : ev (n := 1) ![pt R d 0, 0] (B.ad a ^ p) = 1 := by
    rw [evpow hb, B.adjoint_zero_snd, one_pow]
  rw [e1, e2, e3, e4] at e
  simpa using e
private theorem sum_am_mul_rho_pow_add_bil_ad_mul_hw {R : Type} [CommRing R] {d : ℕ} (p : ℕ) [Fact p.Prime] [CharP R p]
    {O : Type} [CommRing O] [StarRing O] (B : FB R d O) (a : O) (i j : Fin d) :
    ∑ c, am B p c j * rho B a c i ^ p + ∑ c, bil (B.ad a) 1 1 c j * hw B p c i =
      ∑ c, am B p i c * rho B (star a) c j := by
  obtain ⟨g, -, hg, hgb⟩ := first_power_char_p R p d O B
  obtain ⟨h, hh, hχ, hhw⟩ := exists_act_prime_eq_comp1_ptPow p B
  have hLP : ∀ c, Lz c (pow1 B p) = ev (n := 1) ![ptPow R d p 0] (Lz c g) := fun c => by
    rw [hg, Lz_ev_ptPow_pt]
  have e := congrArg (coeff (Finsupp.single ((0 : Fin 1), i) p)) (ev_act_Lz_pow1_add_ev_act_prime_Lz_ad p B a j)
  simp only [hLP] at e
  rw [map_add, coeff_single_prime_ev_of_Z p (Z_act B.A a), hχ, ev_comp1_ptPow_eq_ev p h hh, coeff_ev_pow_one,
    coeff_lin_ev hh, map_sum] at e
  simp only [coeff_mul_C, coeff_ev_pow_one, coeff_Lz, hgb, hhw] at e
  exact e
end PositivityTheory.HtPt.Cb
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (a : O) (u : Fin d → R), alpha B p (((rho B a).map (· ^ p)).mulVec u) = rhoH B a (alpha B p u) := by
  intro R _ p _ _ d O _ _ B a u
  obtain ⟨h, hh, hχ, hhw⟩ := exists_act_prime_eq_comp1_ptPow p B
  have m1 : hw B p * (rho B a).map (· ^ p) = rho B a * hw B p := by
    ext i k
    have e := congrArg (fun F : Pt R 1 d => lin F p i k)
      (act_comm B.A a (p : O) (Z_pt (R := R) (d := d) (n := 1) 0))
    simp only [germCompOne_identityPoint_left] at e
    rw [hχ] at e
    have L : lin (comp1 (B.A.act a) (comp1 h (ptPow R d p 0))) p i k =
        ∑ c, rho B a i c * hw B p c k := by
      show coeff (Finsupp.single ((0 : Fin 1), k) p) (ev ![comp1 h (ptPow R d p 0)] (B.A.act a i)) = _
      rw [ev_comp1_ptPow_eq_ev p h hh, coeff_ev_pow_one, coeff_lin_ev hh]
      simp only [hhw]
      rfl
    have Rr : lin (comp1 (comp1 h (ptPow R d p 0)) (B.A.act a)) p i k =
        ∑ c, hw B p i c * rho B a c k ^ p := by
      show coeff (Finsupp.single ((0 : Fin 1), k) p)
        (ev ![B.A.act a] (ev (n := 1) ![ptPow R d p 0] (h i))) = _
      rw [coeff_single_prime_ev_of_Z p (Z_act B.A a)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hhw]
      rfl
    rw [L, Rr] at e
    simp only [Matrix.mul_apply, Matrix.map_apply]
    exact e.symm
  have m2 : (am B p).transpose * (rho B a).map (· ^ p) =
      (rho B (star a)).transpose * (am B p).transpose - (bil (B.ad a) 1 1).transpose * hw B p := by
    ext i k
    have e := sum_am_mul_rho_pow_add_bil_ad_mul_hw p B a k i
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [eq_sub_iff_add_eq, e]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine Prod.ext ?_ ?_
  · simp [alpha, rhoH, Matrix.mulVec_mulVec, m1]
  · simp [alpha, rhoH, Matrix.mulVec_mulVec, m2, Matrix.sub_mulVec]
end PositivityTheory.HtPt.Cb
