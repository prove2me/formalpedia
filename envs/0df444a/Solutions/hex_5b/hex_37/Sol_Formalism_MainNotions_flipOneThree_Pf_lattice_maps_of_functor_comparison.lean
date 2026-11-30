-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lattice_maps_of_functor_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:26.911809+00:00
-- url     : https://prove2.me/submissions/2c492080-cb62-4863-9feb-774aaa984aab

import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_c2.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeMapsOfFunctorComparison
import Theorems.hex_dd.hex_9e.Thm_Formalism_MainNotions_flipOneThree_Pf_Ar_le_AHH
import Theorems.hex_e5.hex_55.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_add_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_07.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_eq
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_12.hex_35.Thm_Formalism_MainNotions_flipOneThree_Pf_edgeLat_RS
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (h : LatticeFunctorComparison) : RhoSumLatticeMaps := by
  classical
  intro p n' R m hm TT a A B hdeg
  obtain ⟨io, pr, hsum, hL⟩ := h p n' R m hm TT a A B hdeg
  generalize hu : TT.card * ⌈((m : ℝ) + 2) * lgA p a m⌉₊ = u at hL
  set ω : R.Kf := algebraMap R.O R.Kf R.w with hω
  have hω0 : ω ≠ 0 := R.w_ne
  have hpω : (p : R.Kf) = ω ^ 2 := R.p_eq
  let lamj : (TT → ℕ) → Fin n' → Fin (m + 1) → ℤ := fun j => flatW m (fun s => A s - j s) (fun s => B s - j s)
  let d : (TT → ℕ) → ℤ := fun j => AHH TT (ex A) (ex B) - Ar 1 (lamj j)
  have hd : ∀ j, 0 ≤ d j := fun j => sub_nonneg.2 (Ar_le_AHH m (by omega) TT A B j)
  refine ⟨fun j => (ω ^ (-d j)) • io j, fun j => (ω ^ (d j)) • pr j, ?_, ?_⟩
  · intro x
    rw [← hsum x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum x]
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [← zpow_add₀ hω0]
    simp
  intro t c e he j hj

  have src : ∀ (M : Fin n' → Submodule R.O (Fin (m + 1) → R.Kf)), (∀ s, IsLattice R.O (M s)) → ∀ (E : ℤ) x,
      x ∈ scale (ω ^ E) (toVHH TT (ex A) (ex B) (HHten R.O TT (ex A) (ex B) M)) →
      ((p : R.Kf) ^ u) • ((ω ^ (d j)) • pr j) x ∈ scale (ω ^ (E + d j)) (toV (lamj j) (Hten R.O (lamj j) M)) := by
    rintro M hM E x ⟨x0, hx0, rfl⟩
    refine ⟨_, (hL M hM j hj).1 x0 hx0, ?_⟩
    show ω ^ (E + d j) • ((p : R.Kf) ^ u • pr j x0) = (p : R.Kf) ^ u • ((ω ^ (d j)) • pr j) (ω ^ E • x0)
    rw [LinearMap.smul_apply, map_smul, smul_smul, smul_smul, smul_smul, zpow_add₀ hω0]
    congr 1
    ring
  have tst : ∀ (M : Fin n' → Submodule R.O (Fin (m + 1) → R.Kf)), (∀ s, IsLattice R.O (M s)) → ∀ (E : ℤ) Φ,
      Φ ∈ scale (ω ^ E) (Formalism.GradedWeylDivisibility.dualLat R.O R.Kf (toVHH TT (ex A) (ex B) (HHten R.O TT (ex A) (ex B) M))) →
      ((p : R.Kf) ^ (((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j))) • (Φ ∘ₗ ((ω ^ (-d j)) • io j)) ∈
        scale (ω ^ (E + d j)) (Formalism.GradedWeylDivisibility.dualLat R.O R.Kf (toV (lamj j) (Hten R.O (lamj j) M))) := by
    rintro M hM E Φ ⟨Φ0, hΦ0, rfl⟩
    refine ⟨((p : R.Kf) ^ (2 * u)) • (Φ0 ∘ₗ io j), ?_, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hΦ0 _ ((hL M hM j hj).2 y hy)
      refine ⟨(p : R.O) ^ u * b, ?_⟩
      rw [map_mul, hb, map_pow, map_natCast, LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
      simp only [smul_eq_mul]
      ring
    · show ω ^ (E + d j) • ((p : R.Kf) ^ (2 * u) • (Φ0 ∘ₗ io j)) =
        (p : R.Kf) ^ (((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j)) •
          ((ω ^ E • Φ0) ∘ₗ ((ω ^ (-d j)) • io j))
      ext y
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, map_smul]
      have e1 : (p : R.Kf) ^ (((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j)) =
          (p : R.Kf) ^ (2 * u) * ω ^ (d j) * ω ^ (d j) := by
        have hp0 : (p : R.Kf) ≠ 0 := by rw [hpω]; exact pow_ne_zero _ hω0
        have : ((2 * u : ℕ) : ℤ) + AHH TT (ex A) (ex B) - Ar 1 (lamj j) = ((2 * u : ℕ) : ℤ) + d j := by
          simp only [d]; ring
        rw [this, zpow_add₀ hp0, zpow_natCast, mul_assoc]
        congr 1
        rw [hpω, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hω0]
        congr 1
        push_cast
        ring
      rw [e1, zpow_add₀ hω0, zpow_neg]
      have hne : ω ^ (d j) ≠ 0 := zpow_ne_zero _ hω0
      field_simp

  have latE : ∀ e' : Edge R.W R.Qq (m + 1), IsEdge p n' 1 e' →
      (∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ s.val e'.src)) ∧
      (∀ s : Fin n', IsLattice R.O (LeAt p R.ι R.σ R.w s.val e')) ∧
      (∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ s.val e'.tgt)) := by
    intro e' he'
    obtain ⟨gs, hg, h1, h2, h3⟩ := edgeLat_RS R e' he'
    have hD : IsUnit (Formalism.MainNotions.G.LatticeSystems.lb_D (m + 1) 1 ω).det := Formalism.MainNotions.G.LatticeSystems.lb_D_det _ _ _ hω0
    refine ⟨fun s => ⟨gs s.val, hg _, h1 _⟩, fun s => ⟨_, ?_, h2 _⟩, fun s => ⟨_, ?_, h3 _⟩⟩
    · rw [Matrix.det_mul]; exact (hg _).mul hD
    · rw [Matrix.det_mul, Matrix.det_mul]; exact ((hg _).mul hD).mul hD
  have hAr : ∀ E : ℤ, E + -AHH TT (ex A) (ex B) + d j = E + -Ar 1 (lamj j) := fun E => by simp only [d]; ring
  constructor
  · intro x hx
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact scale_add_le R.w hω0 _ _ (hd j) _ (src _ (latE e he).1 _ x hx1)
    · have := src _ (latE e he).2.1 _ x hx2
      have e2 : -AHH TT (ex A) (ex B) + d j = -Ar 1 (lamj j) := by simp only [d]; ring
      rw [e2] at this
      exact this
    · refine SetLike.mem_coe.2 ((Submodule.mem_iInf _).2 fun e' => (Submodule.mem_iInf _).2 fun hc => ?_)
      have hx4 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (SetLike.mem_coe.1 hx3) e') hc
      obtain ⟨x1, ⟨x0, hx0, rfl⟩, hx5⟩ := hx4
      have hx6 : x ∈ scale (ω ^ ((c : ℤ) + -AHH TT (ex A) (ex B)))
          (toVHH TT (ex A) (ex B) (HHten R.O TT (ex A) (ex B) fun s => LeAt p R.ι R.σ R.w s.val e')) := by
        refine ⟨x0, hx0, ?_⟩
        rw [← hx5]
        show ω ^ ((c : ℤ) + -AHH TT (ex A) (ex B)) • x0 = ω ^ (c : ℤ) • (ω ^ (-AHH TT (ex A) (ex B)) • x0)
        rw [smul_smul, zpow_add₀ hω0]
      obtain ⟨y0, hy0, hy1⟩ := src _ (latE e' hc.1).2.1 _ x hx6
      rw [hAr] at hy1
      refine ⟨ω ^ (-Ar 1 (lamj j)) • y0, ⟨y0, hy0, rfl⟩, ?_⟩
      rw [← hy1]
      show ω ^ (c : ℤ) • (ω ^ (-Ar 1 (lamj j)) • y0) = ω ^ ((c : ℤ) + -Ar 1 (lamj j)) • y0
      rw [smul_smul, zpow_add₀ hω0]
  · intro Φ hΦ
    obtain ⟨⟨h1, h2⟩, h3⟩ := hΦ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact scale_add_le R.w hω0 _ _ (hd j) _ (tst _ (latE e he).2.2 _ Φ h1)
    · have := tst _ (latE e he).2.1 _ Φ h2
      have e2 : -AHH TT (ex A) (ex B) + d j = -Ar 1 (lamj j) := by simp only [d]; ring
      rw [e2] at this
      exact this
    · refine SetLike.mem_coe.2 ((Submodule.mem_iInf _).2 fun e' => (Submodule.mem_iInf _).2 fun hc => ?_)
      have h4 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (SetLike.mem_coe.1 h3) e') hc
      obtain ⟨Φ1, ⟨Φ0, hΦ0, rfl⟩, h5⟩ := h4
      have h6 : Φ ∈ scale (ω ^ ((c : ℤ) + -AHH TT (ex A) (ex B))) (Formalism.GradedWeylDivisibility.dualLat R.O R.Kf
          (toVHH TT (ex A) (ex B) (HHten R.O TT (ex A) (ex B) fun s => LeAt p R.ι R.σ R.w s.val e'))) := by
        refine ⟨Φ0, hΦ0, ?_⟩
        rw [← h5]
        show ω ^ ((c : ℤ) + -AHH TT (ex A) (ex B)) • Φ0 = ω ^ (c : ℤ) • (ω ^ (-AHH TT (ex A) (ex B)) • Φ0)
        rw [smul_smul, zpow_add₀ hω0]
      obtain ⟨y0, hy0, hy1⟩ := tst _ (latE e' hc.1).2.1 _ Φ h6
      rw [hAr] at hy1
      refine ⟨ω ^ (-Ar 1 (lamj j)) • y0, ⟨y0, hy0, rfl⟩, ?_⟩
      rw [← hy1]
      show ω ^ (c : ℤ) • (ω ^ (-Ar 1 (lamj j)) • y0) = ω ^ ((c : ℤ) + -Ar 1 (lamj j)) • y0
      rw [smul_smul, zpow_add₀ hω0]
end Formalism.MainNotions.flipOneThree.Pf
