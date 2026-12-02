-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.beta_comp_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:35.544443+00:00
-- url     : https://prove2.me/submissions/1886ce30-70fd-4c7c-83ab-4b99447f342c

import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
import Theorems.hex_26.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Conj_mulp_factors_frobenius
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pow_one_series_in_p
import Theorems.hex_fb.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pow_eq_ev_frobenius
import Theorems.hex_14.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pow_interchange
import Theorems.hex_7a.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Conj_rho_hom
import Theorems.hex_c9.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Conj_NatAct_act_nat_iterated
import Theorems.hex_85.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_bil_pow
import Theorems.hex_e2.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_axOne_pow
import Theorems.hex_a8.hex_b6.Thm_PositivityTheory_HtPt_Cc_pow_sy_at
import Theorems.hex_9e.hex_1d.Thm_PositivityTheory_HtPt_Cc_eval_identity_two
import Theorems.hex_dd.hex_35.Thm_PositivityTheory_HtPt_Ca_ax_sy
import Theorems.hex_59.hex_1a.Thm_PositivityTheory_HtPt_Ca_axOne_compR
import Theorems.hex_64.hex_9b.Thm_PositivityTheory_HtPt_Ca_axOne_compL
import Theorems.hex_03.hex_34.Thm_PositivityTheory_HtPt_Ca_axOne_comp
import Theorems.hex_82.hex_d3.Thm_PositivityTheory_HtPt_Ca_axOne_swap
import Theorems.hex_61.hex_10.Thm_PositivityTheory_HtPt_Ca_axOne_mul
import Theorems.hex_93.hex_38.Thm_PositivityTheory_HtPt_Ca_bil_compR
import Theorems.hex_20.hex_f1.Thm_PositivityTheory_HtPt_Ca_bil_compL
import Theorems.hex_67.hex_78.Thm_PositivityTheory_HtPt_Ca_bil_comp
import Theorems.hex_d4.hex_d2.Thm_PositivityTheory_HtPt_Ca_bil_swap
import Theorems.hex_07.hex_4c.Thm_PositivityTheory_HtPt_Ca_bil_mul_left
import Theorems.hex_b7.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_composition_assoc_frobenius_point
import Theorems.hex_3d.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_left
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_calc_pow
import Theorems.hex_b2.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_axOne_map
import Theorems.hex_39.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Isotropy_bil_map_eq_zero
import Theorems.hex_26.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Conj_dotProduct_beta
import Theorems.hex_2b.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Conj_beta_alpha_apply
import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_6e.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConstantCoeffEv
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ff.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowTwoSymplecticRelationStatement
import Definitions.hex_a5.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOnePowTwoCommutationStatement
import Definitions.hex_ff.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExact
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Isotropy
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
local notation "P₀" => pt R (n := 2) d 0
local notation "P₁" => pt R (n := 2) d 1
variable {O : Type} [CommRing O] [StarRing O]
open PositivityTheory.HtPt.Cc

private theorem max_a3b_ev_pair {R : Type} [CommRing R] {d n : ℕ}
    {a b : Pt R n d} {u v : Pt R 2 d}
    (ha : PositivityTheory.HtPt.Cc.Z a) (hb : PositivityTheory.HtPt.Cc.Z b)
    (hu : PositivityTheory.HtPt.Cc.Z u) (hv : PositivityTheory.HtPt.Cc.Z v) (f : PS R 2 d) :
    ev ![a,b] (ev ![u,v] f) =
      ev ![PositivityTheory.HtPt.Cc.evP ![a,b] u,
        PositivityTheory.HtPt.Cc.evP ![a,b] v] f := by
  rw [PositivityTheory.HtPt.Cc.ev_ev
    (ZZ_cons ha (ZZ_cons hb ZZ_nil)) (ZZ_cons hu (ZZ_cons hv ZZ_nil))]
  simp only [evV_cons, evV_nil]

private theorem max_a3b_evP_pow {R : Type} [CommRing R] {d m n : ℕ}
    {b : Fin m → Pt R n d} (hb : PositivityTheory.HtPt.Cc.ZZ b) (p : ℕ) (j : Fin m) :
    evP b (ptPow R d p j) = fun i => (b j i) ^ p := by
  funext i
  change ev b ((X (j,i)) ^ p) = (b j i) ^ p
  unfold ev
  rw [MvPowerSeries.subst_pow (hasSubst_ev b hb), MvPowerSeries.subst_X (hasSubst_ev b hb)]

private theorem max_a3b_ev_mul {R : Type} [CommRing R] {d m n : ℕ}
    {b : Fin m → Pt R n d} (hb : PositivityTheory.HtPt.Cc.ZZ b) (f g : PS R m d) :
    ev b (f*g) = ev b f * ev b g := by
  unfold ev
  exact MvPowerSeries.subst_mul (hasSubst_ev b hb) f g

private theorem max_a3b_am_mul_hw {p : ℕ} [Fact p.Prime] [CharP R p] (B : FB R d O) :
    am B p * hw B p = (hw B p).transpose * (bil B.sy 1 1 * hw B p + (am B p).transpose) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨V,hV,hact,hlin⟩ := mulp_factors_frobenius R p d O B
  obtain ⟨g,hg,hfirst,hbil⟩ := pow_one_series_in_p R p d O B
  have h0 : PositivityTheory.HtPt.Cc.Z (pt R (n := 2) d 0) := Z_pt 0
  have h1 : PositivityTheory.HtPt.Cc.Z (pt R (n := 2) d 1) := Z_pt 1
  have ht0 : PositivityTheory.HtPt.Cc.Z (ptPow R (n := 2) d p 0) := fun i => by simp [ptPow,hp0]
  have ht1 : PositivityTheory.HtPt.Cc.Z (ptPow R (n := 2) d p 1) := fun i => by simp [ptPow,hp0]
  have hv0 := PositivityTheory.HtPt.Cc.Z_comp1 hV h0
  have hv1 := PositivityTheory.HtPt.Cc.Z_comp1 hV h1
  have ha0 := PositivityTheory.HtPt.Cc.Z_comp1 (B.A.const (p : O)) h0
  have ha1 := PositivityTheory.HtPt.Cc.Z_comp1 (B.A.const (p : O)) h1
  let τ : Fin 2 → Pt R 2 d := ![ptPow R d p 0, ptPow R d p 1]
  have hτ : PositivityTheory.HtPt.Cc.ZZ τ := ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)
  let T (f : PS R 2 d) := ev τ f
  let L : PS R 2 d := ev ![pt R d 0, comp1 V (pt R d 1)] g
  let S : PS R 2 d := ev ![comp1 V (pt R d 0), comp1 V (pt R d 1)] B.sy
  let U : PS R 2 d := ev ![pt R d 1, pt R d 0] L
  let W : PS R 2 d := ev ![comp1 (B.A.act (p : O)) (pt R d 0), pt R d 1] B.sy
  have hAt (j : Fin 2) : comp1 (B.A.act (p : O)) (pt R d j) = comp1 V (ptPow R d p j) := by
    rw [hact, GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.composition_assoc_frobenius_point hp0 (Z_pt j)]
    rfl
  have hL : ev ![pt R d 0, comp1 (B.A.act (p : O)) (pt R d 1)] (pow1 B p) = T L := by
    dsimp [T,L,τ]
    rw [hfirst, max_a3b_ev_pair h0 ha1 ht0 h1, max_a3b_ev_pair ht0 ht1 h0 hv1]
    simp only [max_a3b_evP_pow (ZZ_cons h0 (ZZ_cons ha1 ZZ_nil)),
      evalPoints_coordinatePoint (ZZ_cons h0 (ZZ_cons ha1 ZZ_nil)),
      evalPoints_comp (ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)),
      evalPoints_coordinatePoint (ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)), h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hAt 1]
    rfl
  have hS : ev ![comp1 (B.A.act (p : O)) (pt R d 0),
      comp1 (B.A.act (p : O)) (pt R d 1)] B.sy = T S := by
    dsimp [T,S,τ]
    rw [max_a3b_ev_pair ht0 ht1 hv0 hv1]
    simp only [evalPoints_comp (ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)),
      evalPoints_coordinatePoint (ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)), h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one, hAt 0, hAt 1]
  have hUdef : U = ev ![pt R d 1, comp1 V (pt R d 0)] g := by
    dsimp [U,L]
    rw [max_a3b_ev_pair h1 h0 h0 hv1]
    simp only [evalPoints_comp (ZZ_cons h1 (ZZ_cons h0 ZZ_nil)),
      evalPoints_coordinatePoint (ZZ_cons h1 (ZZ_cons h0 ZZ_nil)), h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hU : ev ![pt R d 1, comp1 (B.A.act (p : O)) (pt R d 0)] (pow1 B p) = T U := by
    rw [hUdef]
    dsimp [T,τ]
    rw [hfirst, max_a3b_ev_pair h1 ha0 ht0 h1, max_a3b_ev_pair ht0 ht1 h1 hv0]
    simp only [max_a3b_evP_pow (ZZ_cons h1 (ZZ_cons ha0 ZZ_nil)),
      evalPoints_coordinatePoint (ZZ_cons h1 (ZZ_cons ha0 ZZ_nil)),
      evalPoints_comp (ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)),
      evalPoints_coordinatePoint (ZZ_cons ht0 (ZZ_cons ht1 ZZ_nil)), h0, h1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hAt 0]
    rfl
  have hpow (f : PS R 2 d) : f ^ p = T (MvPowerSeries.map (frobenius R p) f) := by
    have ht : (fun j : Fin 2 => ptPow R d p j) = τ := by funext j; fin_cases j <;> rfl
    simpa only [ht] using pow_eq_ev_frobenius R p d 2 f
  have hsy := PositivityTheory.HtPt.Cc.pow_sy_at B ha0 h1 p
  have hinter := pow_interchange R d O B p p
  have hbig : (pow2 B p)^p * ev ![pt R d 0, comp1 (B.A.act (p : O)) (pt R d 1)] (pow1 B p) * W^p =
      (pow1 B p)^p * ev ![comp1 (B.A.act (p : O)) (pt R d 0), comp1 (B.A.act (p : O)) (pt R d 1)] B.sy *
        ev ![pt R d 1, comp1 (B.A.act (p : O)) (pt R d 0)] (pow1 B p) := by
    dsimp [W]
    linear_combination (ev ![comp1 (B.A.act (p : O)) (pt R d 0), pt R d 1] B.sy)^p * hinter
      + (pow1 B p)^p * hsy
  rw [hL,hS,hU,hpow (pow2 B p),hpow (pow1 B p),hpow W] at hbig
  have hT : T (MvPowerSeries.map (frobenius R p) (pow2 B p) * L * MvPowerSeries.map (frobenius R p) W) =
      T (MvPowerSeries.map (frobenius R p) (pow1 B p) * S * U) := by
    simpa only [T,max_a3b_ev_mul hτ] using hbig
  have hρ : rho B (p : O) = 0 := by
    obtain ⟨ρ,hρ⟩ := rho_hom R d O B
    rw [← hρ (p : O), map_natCast]
    ext i j
    simp [Matrix.natCast_apply, CharP.cast_eq_zero R p]
  have hax := (GlobalTheory.CompanionTheory.Ar.Conj.NatAct.act_nat_iterated R d O B).2.2.2 p
  have hsyax := PositivityTheory.HtPt.Ca.ax_sy B
  have hLax : AxOne L := PositivityTheory.HtPt.Ca.axOne_compR hg hV
  have hSax : AxOne S := PositivityTheory.HtPt.Ca.axOne_comp hsyax hV hV
  have hUax : AxOne U := PositivityTheory.HtPt.Ca.axOne_swap hLax
  have hWax : AxOne W := PositivityTheory.HtPt.Ca.axOne_compL hsyax (B.A.const (p : O))
  have hfirstzero : bil (pow1 B p) 1 1 = 0 := by
    rw [hfirst]
    exact (GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.calc_left hg hp0 hp1).2
  have hWzero : bil W 1 1 = 0 := by
    dsimp [W]
    rw [PositivityTheory.HtPt.Ca.bil_compL hsyax (B.A.const (p : O))]
    change (rho B (p : O)).transpose * bil B.sy 1 1 = 0
    rw [hρ, Matrix.transpose_zero, zero_mul]
  have hrightzero : bil (ev ![pt R d 0, comp1 (B.A.act (p : O)) (pt R d 1)] B.sy) 1 1 = 0 := by
    rw [PositivityTheory.HtPt.Ca.bil_compR hsyax (B.A.const (p : O))]
    change bil B.sy 1 1 * rho B (p : O) = 0
    rw [hρ,mul_zero]
  have hpowerzero : bil (B.sy^p) 1 1 = 0 := by
    rw [GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha.bil_pow hsyax (by decide)]
    ext i j
    simp [nsmul_eq_mul, CharP.cast_eq_zero R p]
  have hsecondzero : bil (pow2 B p) 1 1 = 0 := by
    have heq := PositivityTheory.HtPt.Cc.pow_sy_at B h0 h1 p
    simp only [PositivityTheory.HtPt.Cc.eval_identity_two] at heq
    have hc := congrArg (fun f : PS R 2 d => bil f 1 1) heq
    rw [PositivityTheory.HtPt.Ca.bil_mul_left hax.2 (GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha.axOne_pow hsyax p),
      PositivityTheory.HtPt.Ca.bil_mul_left (PositivityTheory.HtPt.Ca.axOne_compR hsyax (B.A.const (p : O)))
        (PositivityTheory.HtPt.Ca.axOne_swap hax.1),
      PositivityTheory.HtPt.Ca.bil_swap, hfirstzero, Matrix.transpose_zero, hrightzero,hpowerzero,add_zero,zero_add] at hc
    exact hc
  have hr := GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.axOne_map (frobenius R p) hax.2
  have hq := GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.axOne_map (frobenius R p) hax.1
  have hs := GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.axOne_map (frobenius R p) hWax
  have hcoeff := congrArg (fun f : PS R 2 d => bil f p p) hT
  dsimp [T,τ] at hcoeff
  rw [GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.calc_pow
      (PositivityTheory.HtPt.Ca.axOne_mul (PositivityTheory.HtPt.Ca.axOne_mul hr hLax) hs) hp,
    GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.calc_pow
      (PositivityTheory.HtPt.Ca.axOne_mul (PositivityTheory.HtPt.Ca.axOne_mul hq hSax) hUax) hp,
    PositivityTheory.HtPt.Ca.bil_mul_left (PositivityTheory.HtPt.Ca.axOne_mul hr hLax) hs,
    PositivityTheory.HtPt.Ca.bil_mul_left hr hLax,
    PositivityTheory.HtPt.Ca.bil_mul_left (PositivityTheory.HtPt.Ca.axOne_mul hq hSax) hUax,
    PositivityTheory.HtPt.Ca.bil_mul_left hq hSax,
    GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.bil_map_eq_zero (frobenius R p) hsecondzero,
    GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.bil_map_eq_zero (frobenius R p) hfirstzero,
    GlobalTheory.CompanionTheory.Ar.Conj.Isotropy.bil_map_eq_zero (frobenius R p) hWzero,
    zero_add,add_zero,zero_add] at hcoeff
  have hLb : bil L 1 1 = am B p * hw B p := by
    dsimp [L]
    rw [PositivityTheory.HtPt.Ca.bil_compR hg hV,hbil,hlin]
  have hSb : bil S 1 1 = (hw B p).transpose * bil B.sy 1 1 * hw B p := by
    dsimp [S]
    rw [PositivityTheory.HtPt.Ca.bil_comp hsyax hV hV,hlin]
  have hUb : bil U 1 1 = (hw B p).transpose * (am B p).transpose := by
    dsimp [U]
    rw [PositivityTheory.HtPt.Ca.bil_swap,hLb,Matrix.transpose_mul]
  rw [hLb,hSb,hUb] at hcoeff
  simpa only [mul_add,mul_assoc] using hcoeff

theorem solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type)
    [CommRing O] [StarRing O] (B : FB R d O),
    (∀ u y, u ⬝ᵥ beta B p y = pairH B (alpha B p u) y) ∧ beta B p ∘ₗ alpha B p = 0 := by
  intro R _ p _ _ d O _ _ B
  refine ⟨dotProduct_beta B p, ?_⟩
  apply LinearMap.ext
  intro u
  change beta B p (alpha B p u) = 0
  rw [beta_alpha_apply]
  have hmat : (hw B p).transpose * (am B p).transpose - am B p * hw B p +
      (hw B p).transpose * bil B.sy 1 1 * hw B p = 0 := by
    rw [max_a3b_am_mul_hw B, mul_add, ← mul_assoc]
    abel
  rw [hmat, Matrix.zero_mulVec]
