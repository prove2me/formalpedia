-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.UUA.uu_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:17:09.49894+00:00
-- url     : https://prove2.me/submissions/a19ebe2f-e48b-4e26-8e5d-7c3915cdf3b3

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_6f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsCeil
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_72.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_v_inv_coe
import Theorems.hex_02.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_wt_coe_of_ne
import Theorems.hex_83.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_chart_of_point
import Theorems.hex_e6.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_coordsF
import Theorems.hex_e1.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_exists_fam_rep
import Theorems.hex_ae.hex_f4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_fam_eq_zero
import Theorems.hex_b8.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_fam_sum_f
import Theorems.hex_80.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_hformF
import Theorems.hex_5d.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_sval_zero_of
import Theorems.hex_c7.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_vge_coords
import Theorems.hex_20.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n1a
import Theorems.hex_bd.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_vge_of_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TWO TWM SectionScalarValuation IsLocalRing QForm
namespace ReciprocityTheory.ChartRestriction.G.DVR.UUA
theorem _root_.solution (hG : GlobalFnsSt) (hT : TwistBaseChangeStatement) (hR : RepsXSt) (hC : CeilSt) : UUStatement := by
  intro V _ _ _ ϖ hϖ D Q hQ F _ _ v hv hF k hk
  classical
  have hL := D.toPre.P.isLB
  obtain ⟨rep, hcov, hdis, hinj⟩ := hR D.toPre.X k hk
  have hπ : v (algVF (F := F) ϖ) = 1 := by
    have e := hv (algebraMap V (FractionRing V) ϖ) 1 ⟨1, by simp⟩
    simpa [algVF] using e
  choose lam hlam0 hlam using fun a => hC F v (algVF ϖ) hπ hF ((Q (rep a) : ℚ) / k)
  have exb : ∀ a, ∃ b : Fin (k ^ D.toPre.P.g) → D.toPre.SecB k (rep a),
      ∀ (R' : Type) [CommRing R'] (f : V →+* R'),
      ∀ b' : Fin (k ^ D.toPre.P.g) → LB.Sec (LB.LinComb D.toPre.P.L
          (fun i => (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.toPre.P.A).left ≫ DegPre.famφB D.toPre (rep a) i)
          (DegPre.famε k)),
        (∀ i, IsPullSecLC D.toPre.P.L (DegPre.famφB D.toPre (rep a)) (DegPre.famε k)
          (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.toPre.P.A).left (b i) (b' i)) →
        IsSecBasis (T := Over.mk (Spec.map (CommRingCat.ofHom f))) (A := D.toPre.P.A) _ b' := fun a => by
    obtain ⟨m, b, hm, hb⟩ := hT V D.toPre k hk (rep a)
    subst hm
    exact ⟨b, hb⟩
  choose b hb using exb
  have exF : ∀ a i, ∃ t : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F (rep a)) (DegPre.famε k)),
      ∀ (y : (DegPre.BF D.toPre F).left) J, Good D.toPre.P.L y J →
        sval t (𝟙 _) y J = sval (b a i) (DegPre.prB D.toPre F).left y J := fun a i => by
    obtain ⟨t, ht⟩ := exists_sec hL (hformF k (rep a))
      (pullSec D.toPre.P.L (DegPre.famφB D.toPre (rep a)) (DegPre.famε k) (b a i) (DegPre.prB D.toPre F).left)
    exact ⟨t, fun y J hJ => (ht _ (𝟙 _) y J hJ).trans ((sval_pullSec _ _ _ _ _ y hJ).trans (by rw [Category.id_comp]))⟩
  choose bF hbF using exF
  have hEU := fun a => coordsF (b a) (hb a) (bF a) (hbF a)
  have hcls : ∀ a (x y : D.toPre.X), rep a + k • x = rep a + k • y → x = y := fun a x y e => hinj x y (add_left_cancel e)
  choose Fm hFm0 hFm1 using fun (p : (Fin D.toPre.rank → Fin k) × Fin (k ^ D.toPre.P.g)) =>
    exists_fam_rep (D := D.toPre) (F := F) hG D.tau_bimult k (rep p.1) (hcls p.1) (bF p.1 p.2)
  have hoff : ∀ (p : (Fin D.toPre.rank → Fin k) × Fin (k ^ D.toPre.P.g)) a₀, p.1 ≠ a₀ → ∀ j,
      ((Fm p).s (rep a₀)).f j = 0 := fun p a₀ hne =>
    hFm1 p _ (fun mu e => hne (hdis p.1 a₀ mu 0 (by rw [e, smul_zero, add_zero])))
  have comp : ∀ (c : (Fin D.toPre.rank → Fin k) × Fin (k ^ D.toPre.P.g) → F) a₀ j,
      ((∑ p, c p • (lam p.1 • Fm p)).s (rep a₀)).f j =
        ∑ i, resTop _ (gF D.toPre F (c (a₀, i) * lam a₀)) * (bF a₀ i).f j := by
    intro c a₀ j
    rw [fam_sum_f, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀ (fun a _ hne => Finset.sum_eq_zero fun i _ => by
      rw [DVR.smul_f, hoff (a, i) a₀ hne j, MulZeroClass.mul_zero, MulZeroClass.mul_zero]) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 := hFm0 (a₀, i)
    dsimp only at h0
    rw [DVR.smul_f, h0, map_mul, resTop, resTop, resTop, map_mul, _root_.mul_assoc]
  have hcard : Fintype.card ((Fin D.toPre.rank → Fin k) × Fin (k ^ D.toPre.P.g)) = k ^ (D.toPre.rank + D.toPre.P.g) := by
    simp [Fintype.card_prod, Fintype.card_fun, pow_add]
  let e := Fintype.equivFinOfCardEq hcard
  let S : Finset D.toPre.X := Finset.univ.image rep
  have hS : ∀ χ : D.toPre.X, ∃ α ∈ S, ∃ m0, χ = α + k • m0 := fun χ => by
    obtain ⟨a, mu, h⟩ := hcov χ
    exact ⟨rep a, Finset.mem_image_of_mem _ (Finset.mem_univ _), mu, h.symm⟩
  have hre : ∀ (c : Fin (k ^ (D.toPre.rank + D.toPre.P.g)) → F),
      ∑ t, c t • (lam (e.symm t).1 • Fm (e.symm t)) = ∑ p, c (e p) • (lam p.1 • Fm p) := fun c => by
    rw [← Equiv.sum_comp e.symm (fun p => c (e p) • (lam p.1 • Fm p))]
    simp only [Equiv.apply_symm_apply]
  have hql : ∀ a, ((((Q (rep a) : ℚ) / k : ℚ)) : WithTop ℚ) ≤ v (lam a) := fun a => ((hlam a (lam a)).2 le_rfl)
  refine ⟨fun t => lam (e.symm t).1 • Fm (e.symm t), ?_, fun t => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg t
    rw [hre] at hg
    set p := e.symm t with hp
    have h0 : ∀ j, ((0 : Fam D.toPre F k).s (rep p.1)).f j =
        ∑ i, resTop _ (gF D.toPre F (g (e (p.1, i)) * lam p.1)) * (bF p.1 i).f j := fun j => by
      rw [← comp (fun q => g (e q)) p.1 j, hg]
    have hz := (hEU p.1).2 (fun i => g (e (p.1, i)) * lam p.1) fun y J hJ => by
      have e0 := sval_lin (fun i => gF D.toPre F (g (e (p.1, i)) * lam p.1)) (bF p.1) h0 (𝟙 _) y hJ
      rw [← e0]
      exact sval_zero_of (fun j => rfl) _ y J (hJ.mem _ _)
    have := congrFun hz p.2
    simp only [Pi.zero_apply, mul_eq_zero, hlam0, or_false] at this
    rwa [show (p.1, p.2) = p from rfl, hp, Equiv.apply_symm_apply] at this
  · refine (n1a V ϖ hϖ D Q hQ F v hv k hk S hS _ 0).2 fun α hα => ?_
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hα
    rw [zero_add]
    by_cases h : (e.symm t).1 = a₀
    · subst h
      refine ⟨1, fun _ => lam (e.symm t).1, fun _ => b _ (e.symm t).2, fun _ => bF _ (e.symm t).2,
        fun _ => secScal_of_sval hL fun y J hJ => ?_, fun _ => hql _, fun j => ?_⟩
      · rw [Category.id_comp]; exact (hbF _ _ y J hJ).symm
      · rw [Fin.sum_univ_one, DVR.smul_f, hFm0]; rfl
    · exact vge_of_zero (fun j => by rw [DVR.smul_f, hoff _ a₀ h j, MulZeroClass.mul_zero]) _
  · have hs' := (n1a V ϖ hϖ D Q hQ F v hv k hk S hS s 0).1 hs
    choose c hc using fun a => (hEU a).1 (s.s (rep a))
    have hcv : ∀ a i, ((((Q (rep a) : ℚ) / k : ℚ)) : WithTop ℚ) ≤ v (c a i) := fun a =>
      vge_coords hϖ hv (b a) (hb a) (bF a) (hbF a) (hEU a).2 (hc a)
        (by simpa using hs' (rep a) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    refine ⟨fun t => c (e.symm t).1 (e.symm t).2 / lam (e.symm t).1, fun t => ?_, ?_⟩
    · obtain ⟨ql, hql'⟩ := wt_coe_of_ne (v := v) (hlam0 (e.symm t).1)
      show (0 : WithTop ℚ) ≤ v (c (e.symm t).1 (e.symm t).2 / lam (e.symm t).1)
      rw [div_eq_mul_inv, AddValuation.map_mul, v_inv_coe (v := v) (hlam0 _) hql']
      have hle := (hlam (e.symm t).1 (c (e.symm t).1 (e.symm t).2)).1 (hcv _ _)
      rw [hql'] at hle
      induction h : v (c (e.symm t).1 (e.symm t).2) using WithTop.recTopCoe with
      | top => simp
      | coe qc =>
        rw [h] at hle
        have : ql ≤ qc := by exact_mod_cast hle
        exact_mod_cast (show (0 : ℚ) ≤ qc + -ql by linarith)
    · rw [hre]
      refine sub_eq_zero.1 (fam_eq_zero hG (fun α => ∃ a, rep a = α) (fun χ => by
        obtain ⟨a, mu, h⟩ := hcov χ; exact ⟨rep a, mu, ⟨a, rfl⟩, h⟩) _ fun α ⟨a₀, ha⟩ j => ?_)
      subst ha
      rw [sub_eq_add_neg, DVR.add_f, DVR.neg_f, comp, chart_of_point hL (s.s (rep a₀)) (fun i => gF D.toPre F (c a₀ i))
        (bF a₀) (hc a₀) j, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Equiv.symm_apply_apply, div_mul_cancel₀ _ (hlam0 a₀), sub_self]
  · rintro ⟨c, hcv, rfl⟩
    refine (n1a V ϖ hϖ D Q hQ F v hv k hk S hS _ 0).2 fun α hα => ?_
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hα
    rw [zero_add]
    refine ⟨k ^ D.toPre.P.g, fun i => c (e (a₀, i)) * lam a₀, b a₀, bF a₀,
      fun i => secScal_of_sval hL fun y J hJ => ?_, fun i => ?_, fun j => ?_⟩
    · rw [Category.id_comp]; exact (hbF _ _ y J hJ).symm
    · rw [AddValuation.map_mul]
      calc (((Q (rep a₀) : ℚ) / k : ℚ) : WithTop ℚ) = 0 + (((Q (rep a₀) : ℚ) / k : ℚ) : WithTop ℚ) := (zero_add _).symm
        _ ≤ v (c (e (a₀, i))) + v (lam a₀) := add_le_add (hcv _) (hql a₀)
    · rw [hre, comp]; rfl
end ReciprocityTheory.ChartRestriction.G.DVR.UUA
