-- Prove2me | solution 2 for GlobalTheory.RankOneReduction.main_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:44:09.867799+00:00
-- url     : https://prove2.me/submissions/308abaff-3c76-4711-b17d-d0667fcd6fa3

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_RankOneReduction_eq_unit_mul_pow
import Theorems.hex_e9.hex_ab.Thm_GlobalTheory_RankOneReduction_sh_span
import Theorems.hex_4d.hex_ae.Thm_GlobalTheory_RankOneReduction_pull_span
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_RankOneReduction_span_unit_pow
import Theorems.hex_56.hex_48.Thm_P2M_GlobalTheory_RankOneReduction__D_smulA_9e5ed503fcaf
import Theorems.hex_72.hex_6d.Thm_GlobalTheory_RankOneReduction_red_Q
import Theorems.hex_29.hex_5a.Thm_GlobalTheory_RankOneReduction_j_rel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero
import Theorems.hex_1c.hex_f1.Thm_P2M_GlobalTheory_Present_Pres_j____301fe63d1db3
import Theorems.hex_c5.hex_36.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_85e4617f0208
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    {W : LocWach PD LL O v n₀} {k : Type} [Field k] [Algebra O k]
variable {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
namespace GlobalTheory.RankOneReduction
theorem _root_.solution [Fact l.Prime] [CharP k l] (hp : PD.p = l) (hs : W.s = 1) (p : Pres W F ι τ γ)
    (h1 : ∃ u : (k⟦X⟧)ˣ, ι (vv k) = ((u : k⟦X⟧) : k⸨X⸩) * vv k ^ (l - 1))
    (h2 : ∀ a : k⟦X⟧, ∃ b : k⟦X⟧, ι (a : k⸨X⸩) = (b : k⸨X⸩))
    (hΔ : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    {T A q} (h : Onto T A q) (b : ↥(DΔ W T)) (hb : ∀ c : LetA O n₀, c • (b : W.DD T) = 0 → c = 0)
    (hN : W.N T = Submodule.span (LetA O n₀) {(b : W.DD T)}) (N : Lats k n A.m)
    (hNi : ∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (i : ZMod n) (a : ℤ)
    (hr1 : ∀ x ∈ W.φpull T, ∃ y ∈ W.N T,
      W.Q ^ (-a).toNat • (letE (τ i) : LetA O n₀) • x = W.Q ^ a.toNat • (letE (τ i) : LetA O n₀) • y)
    (hr2 : ∀ y ∈ W.N T, ∃ x ∈ W.φpull T,
      W.Q ^ (-a).toNat • (letE (τ i) : LetA O n₀) • x = W.Q ^ a.toNat • (letE (τ i) : LetA O n₀) • y) :
    pull ((F.D A).φ i) (N (i - 1)) = sh a (N i) := by
  have hd : 0 < l - 1 := Nat.sub_pos_of_lt (Fact.out : l.Prime).one_lt
  have hbN : (b : W.DD T) ∈ W.N T := by rw [hN]; exact Submodule.mem_span_singleton_self _
  have htf : ∀ (j : ZMod n₀) (c : LetA O n₀), c • (letE j : LetA O n₀) • (b : W.DD T) = 0 → c j = 0 := by
    intro j c hc
    rw [smul_smul] at hc
    simpa [letE] using congrFun (hb _ hc) j
  have hspan : ∀ i, N i = Submodule.span k⟦X⟧ {p.j T A q i b} := by
    intro i
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (hNi i y).mp hy
      rw [hN] at hx
      obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨c, -, hc⟩ := j_rel p hΔ h i b x g (by rw [← hg, smul_comm]) (htf _)
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, hNi]
      exact ⟨b, hbN, rfl⟩
  let fb : ↥(DΔ W T) := ⟨W.φD T b, φ_mem W T b⟩
  have hfb : p.j T A q i fb = (F.D A).φ i (p.j T A q (i - 1) b) := p.j_φ' h i b
  rw [hspan, hspan, pull_span R _ ((F.D A).φ_semi i), sh_span, ← hfb]
  have hpull : ∀ x ∈ W.φpull T, ∃ d : LetA O n₀, d • (fb : W.DD T) = x := by
    intro x hx
    rw [← Submodule.mem_span_singleton]
    refine (Submodule.span_le.mpr ?_ : W.φpull T ≤ _) hx
    rintro _ ⟨y, hy, rfl⟩
    rw [hN] at hy
    obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨W.φA g, (φD_smulA T g _).symm⟩
  obtain ⟨y, hy, hc⟩ := hr1 (fb : W.DD T) (Submodule.subset_span ⟨b, hbN, rfl⟩)
  rw [hN] at hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨x, hx, hd'⟩ := hr2 _ hbN
  obtain ⟨d, rfl⟩ := hpull x hx
  set e : LetA O n₀ := letE (τ i) with he
  have hQ := red_Q (W := W) (k := k) hp hs (τ i)
  have hcd : PowerSeries.map (algebraMap O k) (c (τ i)) * PowerSeries.map (algebraMap O k) (d (τ i)) = 1 := by
    have h3 : (W.Q ^ a.toNat * (c * d) - W.Q ^ a.toNat) • e • (b : W.DD T) = 0 := by
      rw [sub_smul, ← hd', sub_eq_zero]
      calc (W.Q ^ a.toNat * (c * d)) • e • (b : W.DD T) = d • W.Q ^ a.toNat • e • c • (b : W.DD T) := by
            simp only [smul_smul]; congr 1; ring
        _ = d • W.Q ^ (-a).toNat • e • (fb : W.DD T) := by rw [hc]
        _ = _ := by simp only [smul_smul]; congr 1; ring
    have h4 := congrArg (PowerSeries.map (algebraMap O k)) (htf _ _ h3)
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, map_sub, map_mul, map_pow, map_zero, hQ] at h4
    apply mul_left_cancel₀ (pow_ne_zero a.toNat (pow_ne_zero (l - 1) (PowerSeries.X_ne_zero (R := k))))
    rw [mul_one]
    exact sub_eq_zero.mp h4
  rcases le_total 0 a with ha | ha
  · have h0 : (-a).toNat = 0 := by omega
    rw [h0, pow_zero, one_smul] at hc
    obtain ⟨c', hc', hj⟩ := j_rel p hΔ h i b fb (W.Q ^ a.toNat * c)
      (by rw [hc]; simp only [smul_smul]; congr 1; ring) (htf _)
    rw [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, hQ] at hc'
    obtain ⟨u, hu⟩ := eq_unit_mul_pow ι hd h1 h2 c' _ (IsUnit.of_mul_eq_one _ hcd) _ hc'
    rw [hj, hu, span_unit_pow, Int.toNat_of_nonneg ha]
  · have h0 : a.toNat = 0 := by omega
    rw [h0, pow_zero, one_smul] at hd'
    obtain ⟨c', hc', hj⟩ := j_rel p hΔ h i fb b (W.Q ^ (-a).toNat * d)
      (by rw [← hd']; simp only [smul_smul]; congr 1; ring)
      (fun z hz => htf _ z (by
        rw [← hd']
        calc z • W.Q ^ (-a).toNat • e • d • (fb : W.DD T) = (W.Q ^ (-a).toNat * d) • z • e • (fb : W.DD T) := by
              simp only [smul_smul]; congr 1; ring
          _ = 0 := by rw [hz, smul_zero]))
    rw [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, hQ] at hc'
    obtain ⟨u, hu⟩ := eq_unit_mul_pow ι hd h1 h2 c' _ (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hcd)) _ hc'
    rw [← sh_span, hj, hu, span_unit_pow, sh_span, smul_smul, ← zpow_add₀ (vv_ne_zero k),
      Int.toNat_of_nonneg (by omega), add_neg_cancel, zpow_zero, one_smul]
end GlobalTheory.RankOneReduction
