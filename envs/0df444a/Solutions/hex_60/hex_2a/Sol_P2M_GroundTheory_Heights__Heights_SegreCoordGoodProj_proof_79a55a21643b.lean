-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_proof_79a55a21643b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:28.872924+00:00
-- url     : https://prove2.me/submissions/d77f7153-e9e9-42d7-a830-be4f63097bbc

import Mathlib
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_bb.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreCoordGoodProj
import Definitions.hex_d2.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreCoordGoodProj
import Theorems.hex_5e.hex_19.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_exists_monic_coeff_zero_ne_c6819acb24cb
import Theorems.hex_f1.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_evQ_segQ_ccbce2b0c3b4
import Theorems.hex_1f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_segre_scaleBlock_124690bb4980
import Theorems.hex_7a.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_evQ_forms_b88abb73bfef
import Theorems.hex_0b.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_evQ_aeval_18cf22fe483c
import Theorems.hex_38.hex_89.Thm_P2M_GroundTheory_Heights__Heights_SegreCoordGoodProj_false_of_forms_vanish_c8ace799b146
import Theorems.hex_64.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_eval__subst_c4b20e76fad2
import Theorems.hex_82.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_eval_cons_one_ne_zero
import Theorems.hex_36.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_linear_normalization
import Theorems.hex_e8.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_forms_not_algebraicIndependent
import Theorems.hex_c7.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_homogeneousComponent_totalDegree_ne_zero
import Theorems.hex_18.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isDomain_qQuot
import Theorems.hex_e3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_scaleBlock_mem_zeroLocus
import Theorems.hex_72.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_subst_coeff_totalDegree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights
namespace SegreCoordGoodProj
theorem _root_.solution : SegreCoordGoodProj.Statement := by
  intro K _ ι _ P e i hP ⟨z0, hz0, hz0i⟩
  classical
  obtain ⟨r, hr, L, hL⟩ := exists_linear_normalization (k := ℚ) (segQ P) (e + 1)
    (fun r L hr => forms_not_algebraicIndependent P e hP hr L)
  obtain ⟨⟨k0⟩, ⟨hprime, hhom, -⟩, hH, -⟩ := hP
  have := isDomain_qQuot P hprime hH
  cases r with
  | zero => exact (SegreCoordGoodProj.false_of_forms_vanish P hhom k0 L hL hz0 fun j => j.elim0).elim
  | succ r' =>
  have hw : segQ P i ≠ 0 := fun h =>
    hz0i (by rw [← SegreCoordGoodProj.evQ_segQ P z0 hz0, h, map_zero])
  obtain ⟨p, hpm, hp, hc0⟩ := SegreCoordGoodProj.exists_monic_coeff_zero_ne _ hw (hL i)
  set c0 := p.coeff 0 with hc0def
  have hsupp : ∀ m ∈ (homogeneousComponent c0.totalDegree c0).support,
      Finsupp.degree m = c0.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    by_contra hne
    exact hm (if_neg hne)
  obtain ⟨lam, hlam⟩ := exists_eval_cons_one_ne_zero _ _ hsupp
    (homogeneousComponent_totalDegree_ne_zero hc0)
  let Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ) :=
    { toFun := fun w j => Fin.cases (w i) (fun j' : Fin e => if h : (j' : ℕ) < r' then
          ∑ t, ((L (Fin.succ ⟨j', h⟩) t - lam ⟨j', h⟩ * L 0 t : ℚ) : ℂ) * w t else 0) j
      map_add' := by
        intro w w'
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · simp only [Fin.cases_succ, Pi.add_apply]
          split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c w
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨Ψ, fun z hz hΨ => ?_, fun w => rfl⟩
  set V : Fin (r' + 1) → ℂ := fun j => ∑ t, (L j t : ℂ) * segre z t with hVdef
  have hzi : segre z i = 0 := congrFun hΨ 0
  have hVs : ∀ j : Fin r', V j.succ = lam j * V 0 := by
    intro j
    have h := congrFun hΨ (Fin.succ ⟨j, by omega⟩)
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ, dif_pos j.2, Fin.eta,
      Pi.zero_apply] at h
    simp only [hVdef]
    rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    ring
  by_cases hs : V 0 = 0
  · refine SegreCoordGoodProj.false_of_forms_vanish P hhom k0 L hL hz fun j => ?_
    refine Fin.cases hs (fun j => ?_) j
    exact (hVs j).trans (by rw [hs, mul_zero])
  let g : Polynomial ℂ := (subst lam c0).map
    ((aeval (0 : Fin r' → ℂ) : MvPolynomial (Fin r') ℚ →ₐ[ℚ] ℂ) : MvPolynomial (Fin r') ℚ →+* ℂ)
  have hgD : g.coeff c0.totalDegree ≠ 0 := by
    simp only [g, Polynomial.coeff_map, subst_coeff_totalDegree]
    simpa using hlam
  have hroot : ∀ x : ℂ, x ≠ 0 → g.eval x = 0 := by
    intro x hx
    have hc : x / V 0 ≠ 0 := div_ne_zero hx hs
    have hzc := scaleBlock_mem_zeroLocus P hhom k0 hc hz
    set u : Fin (r' + 1) → ℂ := fun j => x / V 0 * V j with hudef
    have hu0 : u 0 = x := div_mul_cancel₀ x hs
    have hu' : (fun j : Fin r' => u j.succ - lam j • u 0) = 0 := by
      funext j
      simp only [hudef, hVs j, Rat.smul_def, Pi.zero_apply]
      ring
    have h1 : aeval u c0 = 0 := by
      have := congrArg (evQ P _ hzc) hp
      rw [Polynomial.hom_eval₂, SegreCoordGoodProj.evQ_segQ, SegreCoordGoodProj.segre_scaleBlock, hzi,
        mul_zero, Polynomial.eval₂_at_zero, map_zero, RingHom.comp_apply] at this
      rw [← this, AlgHom.coe_toRingHom, SegreCoordGoodProj.evQ_aeval]
      refine congrArg (fun v => aeval v c0) (funext fun j => ?_)
      rw [SegreCoordGoodProj.evQ_forms]
      simp only [SegreCoordGoodProj.segre_scaleBlock, hudef, hVdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    have h2 := eval₂_subst lam u c0
    rw [hu', hu0, h1] at h2
    rw [Polynomial.eval_map]
    exact h2
  have hg0 : g = 0 := Polynomial.eq_zero_of_infinite_isRoot g
    (Set.Infinite.mono (fun x hx => hroot x hx) (Set.finite_singleton (0 : ℂ)).infinite_compl)
  exact hgD (by rw [hg0, Polynomial.coeff_zero])
end SegreCoordGoodProj
end GroundTheory.Heights₂.Heights
