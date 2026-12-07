-- Prove2me | solution 2 for GlobalTheory.BaseSen.sen_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:25.332535+00:00
-- url     : https://prove2.me/submissions/018d13be-b0c1-4977-a08e-444d04ac4a27

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Definitions.hex_67.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultTransport
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_14.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultisetBaseLatticeEqJumpsMod
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_BaseSen_X_smul_eq
import Theorems.hex_dd.hex_d2.Thm_GlobalTheory_BaseSen_sen_eq_rootMultiplicity
import Theorems.hex_6b.hex_63.Thm_P2M_GlobalTheory_BaseSen_______d1fda7ecf4f0
import Theorems.hex_10.hex_66.Thm_GlobalTheory_BaseSen_smul_mem
import Theorems.hex_2c.hex_93.Thm_GlobalTheory_BaseSen_coord_inv
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_de.Thm_GlobalTheory_PhiGam_Window_nab_mem_sh
import Theorems.hex_69.hex_25.Thm_GlobalTheory_PhiGam_Window_vv_ne_zero
import Theorems.hex_76.hex_18.Thm_GlobalTheory_PhiGam_condC_iff_nab_mem
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_PhiGam_nab_apply_eq
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.BaseSen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
variable {W} {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
namespace GlobalTheory.BaseSen
theorem _root_.solution [IsDomain O] (p : Pres W F ι τ γ) (hp : ((PD.p : ℕ) : k) = 0)
    (hinv : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    {T : LocLat G Qp LL O} {A : Ob k G} {q} (hO : Onto T A q) {m : ℕ} (hm : m ≤ A.m) (b : Fin m → ↥(W.NΔ T))
    (hli : LinearIndependent (LetA O n₀) fun j => (b j : W.DD T))
    (hsp : W.N T = Submodule.span (LetA O n₀) (Set.range fun j => (b j : W.DD T)))
    (ν : Module.End O ↥(W.NΔ T))
    (hν : ∀ y : ↥(W.NΔ T), W.γD T γ y - y = W.π₀ • ((ν y : ↥(W.NΔ T)) : W.DD T)) (i : ZMod n)
    (N : Submodule k⟦X⟧ (Vc k A.m))
    (hN : ∀ y, y ∈ N ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (hL : IsLat N)
    (M : Matrix (Fin m) (Fin m) O)
    (hM : ∀ j, ∃ z ∈ W.N T, (letE (τ i) : LetA O n₀) • (((ν (b j) - ∑ j', M j' j • b j' : ↥(W.NΔ T))) : W.DD T) =
      (W.π₀ + (PD.p : LetA O n₀)) • z) (x : k) :
    sen ((F.D A).γ i) N x = (M.charpoly.map (algebraMap O k)).rootMultiplicity x := by
  let inc : ↥(W.NΔ T) →+ ↥(DΔ W T) :=
    { toFun := fun y => ⟨y.1, y.2.2⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let J : ↥(W.NΔ T) →+ Vc k A.m := (p.j T A q i).comp inc
  have hJ : ∀ y, J y = p.j T A q i ⟨y.1, y.2.2⟩ := fun _ => rfl
  have hJN : ∀ y, J y ∈ N := fun y => (hN _).2 ⟨_, y.2.1, rfl⟩
  have hsur : ∀ y ∈ N, ∃ x, J x = y := fun y hy => by
    obtain ⟨x, h1, h2⟩ := (hN y).1 hy
    exact ⟨⟨x.1, h1, x.2⟩, h2⟩
  have hs : ∀ (a : LetA O n₀) (c : k⟦X⟧) (x y : ↥(W.NΔ T)),
      ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) (a (τ i)) : k⟦X⟧) : k⸨X⸩) →
      (y : W.DD T) = a • (x : W.DD T) → J y = c • J x := fun a c x y h1 h2 =>
    p.j_smul T A q hO i a c (inc x) (inc y) h1 h2
  have hιX : ι ((PowerSeries.X : k⟦X⟧) : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) W.π₀₁ : k⟦X⟧) : k⸨X⸩) := by
    rw [← vv_eq_coe_X, p.ι_v]
  have hO' : ∀ (c : O) y, J (c • y) = algebraMap O k c • J y := by
    intro c y
    rw [hs (algebraMap O _ c) (PowerSeries.C (algebraMap O k c)) y (c • y) ?_ (algebraMap_smul _ c _).symm]
    · exact algebraMap_smul k⟦X⟧ _ _
    · have : (algebraMap O (LetA O n₀) c) (τ i) = PowerSeries.C c := rfl
      rw [this, PowerSeries.map_C]
      exact ι.commutes _
  have hnab : ∀ y, nab ((F.D A).γ i) (J y) = J (ν y) := by
    intro y
    have h0 : W.γD T γ y ∈ W.NΔ T := ⟨W.N_Γ T γ _ y.2.1, γ_mem W T γ (inc y)⟩
    have h1 : J ⟨_, h0⟩ = (F.D A).γ i (J y) := p.j_γ T A q hO i (inc y) (inc ⟨_, h0⟩) rfl
    have h2 := hs W.π₀ PowerSeries.X (ν y) (⟨_, h0⟩ - y) hιX (hν y)
    rw [nab_apply_eq, ← h1, ← map_sub, h2, X_smul_eq, zpow_one, inv_smul_smul₀ (vv_ne_zero k)]
  have hcoord : ∀ z ∈ W.N T, ∃ a : Fin m → LetA O n₀, ∑ j, a j • (b j : W.DD T) = z := fun z hz => by
    rw [hsp] at hz
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hz
  have hspan : N = Submodule.span k⟦X⟧ (Set.range fun j => J (b j)) := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hJN _))
    obtain ⟨x, rfl⟩ := hsur y hy
    obtain ⟨a, ha⟩ := hcoord x x.2.1
    have hai := coord_inv W T _ (fun j => (b j).2.2) hli a (by rw [ha]; exact x.2.2)
    have hx : x = ∑ j, (⟨a j • (b j : W.DD T), (W.N T).smul_mem _ (b j).2.1,
        smul_mem W T (hai j) (b j).2.2⟩ : ↥(W.NΔ T)) := Subtype.ext (by rw [← ha]; simp)
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨c, hc⟩ := hinv (a j (τ i)) fun δ hδ => congrFun (hai j δ hδ) (τ i)
    rw [hs (a j) c (b j) _ hc rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have htop : ⊤ ≤ Submodule.span k⸨X⸩ (Set.range fun j => J (b j)) := by
    rw [← hL.2, hspan, Submodule.span_span_of_tower]
  have hli' : LinearIndependent k⸨X⸩ fun j => J (b j) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank htop ?_
    have := finrank_le_of_span_eq_top (top_le_iff.1 htop)
    simp only [Module.finrank_fin_fun, Fintype.card_fin] at this ⊢
    omega
  have hC : ∀ y ∈ N, nab ((F.D A).γ i) y ∈ N := fun y hy => by
    obtain ⟨x, rfl⟩ := hsur y hy
    rw [hnab]; exact hJN _
  have hq : PowerSeries.map (algebraMap O k) (W.π₀₁ + (PD.p : O⟦X⟧)) = PowerSeries.map (algebraMap O k) W.π₀₁ := by
    rw [map_add, map_natCast, ← map_natCast (PowerSeries.C (R := k)), hp, map_zero, add_zero]
  have hq0 : W.π₀₁ + (PD.p : O⟦X⟧) ≠ 0 := by
    intro h
    rw [h, map_zero] at hq
    have h1 := p.ι_v
    rw [← hq, map_zero, map_eq_zero] at h1
    exact vv_ne_zero k h1
  have hqi : ∀ δ ∈ W.DelF, W.γA δ (W.π₀ + (PD.p : LetA O n₀)) = W.π₀ + (PD.p : LetA O n₀) := fun δ hδ => by
    rw [map_add, map_natCast]
    congr 1
    exact funext fun _ => γ₀_π₀ W hδ
  have hei : ∀ δ ∈ W.DelF, W.γA δ (letE (τ i) : LetA O n₀) = letE (τ i) := fun δ _ => by
    funext t
    change W.γ₀ δ (letE (τ i) t) = _
    by_cases h : t = τ i
    · subst h; simp [letE]
    · simp [letE, h]
  rw [← Matrix.charpoly_map]
  refine sen_eq_rootMultiplicity _ (fun j => J (b j)) (hli'.restrict_scalars' k⟦X⟧) N hspan hC
    (fun y hy => Window.nab_mem_sh R ((F.D A).γ_semi i) ((condC_iff_nab_mem _ _).2 hC) 1 hy) _ (fun j => ?_) x
  obtain ⟨z, hz, hzz⟩ := hM j
  set w := ν (b j) - ∑ j', M j' j • b j' with hw
  have hwi : (letE (τ i) : LetA O n₀) • (w : W.DD T) ∈ W.NΔ T :=
    ⟨(W.N T).smul_mem _ w.2.1, smul_mem W T hei w.2.2⟩
  obtain ⟨a, rfl⟩ := hcoord z hz
  have hai := coord_inv W T _ (fun j => (b j).2.2) hli (fun j => (W.π₀ + (PD.p : LetA O n₀)) * a j) (by
    simp only [mul_smul, ← Finset.smul_sum, ← hzz]; exact hwi.2)
  have hzi : ∑ j, a j • (b j : W.DD T) ∈ W.NΔ T := by
    refine ⟨hz, (DΔ W T).sum_mem fun j _ => smul_mem W T (fun δ hδ => ?_) (b j).2.2⟩
    have h1 := hai j δ hδ
    rw [map_mul, hqi δ hδ] at h1
    funext t
    exact mul_left_cancel₀ hq0 (congrFun h1 t)
  have h1 : J ⟨_, hwi⟩ = (1 : k⟦X⟧) • J w := hs (letE (τ i)) 1 w _ (by simp [letE]) rfl
  have h2 : J ⟨_, hwi⟩ = (PowerSeries.X : k⟦X⟧) • J ⟨_, hzi⟩ :=
    hs (W.π₀ + (PD.p : LetA O n₀)) PowerSeries.X _ _ (by rw [hιX, ← hq]; rfl) hzz
  refine mem_sh_iff_exists.2 ⟨_, hJN ⟨_, hzi⟩, ?_⟩
  rw [← X_smul_eq, ← h2, h1, one_smul, hw, map_sub, map_sum, hnab]
  simp only [hO', Matrix.map_apply]
end GlobalTheory.BaseSen
