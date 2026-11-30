-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.liftF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:04:32.279182+00:00
-- url     : https://prove2.me/submissions/be594227-ecf7-4a7a-b978-8cacdfcb72ad

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Theorems.hex_5b.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_Br_lc_pow
import Theorems.hex_ea.hex_43.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_map_mem_Z1D__0bf81113516b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7d.hex_35.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_C
import Theorems.hex_98.hex_bf.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_map
import Theorems.hex_45.hex_47.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_smul
import Theorems.hex_99.hex_2e.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_sub
import Theorems.hex_cb.hex_72.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_surj
import Theorems.hex_18.hex_b4.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot___e5607a617508
import Theorems.hex_68.hex_1c.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__753441a3469d
import Theorems.hex_6d.hex_56.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_d__979835256bf3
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


section
noncomputable section
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}
private theorem inv_lemma' {T : LocLat G Qp LL O} (w : ↥(W.wachCocyclesDelta T)) (δ : W.Gam) (hδ : δ ∈ W.DelF) :
    W.γD T δ (w : W.DD T × W.DD T).1 = (w : W.DD T × W.DD T).1 ∧
      W.γD T δ (w : W.DD T × W.DD T).2 = (w : W.DD T × W.DD T).2 := by
  obtain ⟨⟨x, y⟩, hw⟩ := w
  simp only [Formalism.BasicNotions.LocWach.wachCocyclesDelta, Formalism.BasicNotions.herrZ1Δ, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.prodMap_apply,
    Prod.mk_sub_mk, Prod.mk_eq_zero, sub_eq_zero] at hw
  exact hw.2 δ hδ
end Formalism.MainNotions.WachCoordinates.Br
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {F : LatHom T₁.L T₂.L} {C₁ : Coord W I T₁} {C₂ : Coord W I T₂}
    (h : CoordHom C₁ C₂ F) (hs : W.s = 1) (hp : PD.p ≠ 2) (herr : Formalism.MainNotions.DeltaInvariantLattices.p2aK W T₂)
    (nat : W.ClKNat) (e : ℕ)
    (key : ∀ κ ∈ Zf C₂, ∃ κ₁ ∈ Zf C₁,
      (latOf C₂).IsCobound (I.Bs.lc ^ e • κ.1 - fun i => (latHomOf h).f (κ₁.1 i))
        (I.Bs.lc ^ e • κ.2 - fun i => (latHomOf h).f (κ₁.2 i))) :
    F.LiftF PD e := by
  intro c hc
  have hcZ : c ∈ latticeCocycles T₂.L := (Submodule.mem_inf.1 hc).1
  have hsurj : Function.Surjective (W.clK T₂) := (herr hs hp).1
  have hker : ∀ w : ↥(W.wachCocyclesDelta T₂), W.clK T₂ w = 0 ↔ ∃ m : W.DD T₂, Formalism.MainNotions.DeltaInvariantLattices.DInv W T₂ m ∧
      (w : W.DD T₂ × W.DD T₂) = (W.φD T₂ m - m, W.γD T₂ W.gamK m - m) := (herr hs hp).2
  obtain ⟨w, hw⟩ : ∃ w : ↥(W.wachCocyclesDelta T₂),
      W.clK T₂ w = Submodule.mkQ ((latticeCoboundaries T₂.L).comap (latticeCocycles T₂.L).subtype) ⟨c, hcZ⟩ :=
    hsurj (Submodule.mkQ ((latticeCoboundaries T₂.L).comap (latticeCocycles T₂.L).subtype) ⟨c, hcZ⟩)
  obtain ⟨y1, hy1⟩ := tot_surj C₂ (w : W.DD T₂ × W.DD T₂).1 (fun δ hδ => (inv_lemma' w δ hδ).1)
  obtain ⟨y2, hy2⟩ := tot_surj C₂ (w : W.DD T₂ × W.DD T₂).2 (fun δ hδ => (inv_lemma' w δ hδ).2)
  have hκ : ((y1, y2) : (ZMod n → C₂.V) × (ZMod n → C₂.V)) ∈ Zf C₂ := by
    show totP C₂ (y1, y2) ∈ ZfD W T₂
    have ht : totP C₂ (y1, y2) = (w : W.DD T₂ × W.DD T₂) := Prod.ext hy1 hy2
    rw [ht]
    refine ⟨w, ?_, rfl⟩
    show W.clK T₂ w ∈ latticeFiniteCohomology PD T₂.L
    rw [hw]
    exact ⟨⟨c, hcZ⟩, hc, rfl⟩
  obtain ⟨κ₁, hκ₁, hcob⟩ := key (y1, y2) hκ
  obtain ⟨m, hm1, hm2⟩ := hcob
  obtain ⟨w₁, hw₁, hw₁e⟩ : ∃ w₁, w₁ ∈ (latticeFiniteCohomology PD T₁.L).comap (W.clK T₁) ∧
      (W.wachCocyclesDelta T₁).subtype w₁ = totP C₁ κ₁ := hκ₁
  obtain ⟨z₁, hz₁, hz₁e⟩ : ∃ z₁, z₁ ∈ (latticeFiniteCocycles PD T₁.L).comap (latticeCocycles T₁.L).subtype ∧
      Submodule.mkQ ((latticeCoboundaries T₁.L).comap (latticeCocycles T₁.L).subtype) z₁ = W.clK T₁ w₁ := hw₁
  have hw1e1 : tot C₁ κ₁.1 = (w₁ : W.DD T₁ × W.DD T₁).1 := (congrArg Prod.fst hw₁e).symm
  have hw1e2 : tot C₁ κ₁.2 = (w₁ : W.DD T₁ × W.DD T₁).2 := (congrArg Prod.snd hw₁e).symm
  have e1 : (((PD.p : ℕ) : O) ^ e) • (w : W.DD T₂ × W.DD T₂).1 - W.map F (w₁ : W.DD T₁ × W.DD T₁).1
      = W.φD T₂ (tot C₂ m) - tot C₂ m := by
    have h1 : I.Bs.lc ^ e • y1 - (fun i => (latHomOf h).f (κ₁.1 i)) = (latOf C₂).dφ m := hm1
    have h1' := congrArg (tot C₂) h1
    rw [tot_sub, tot_smul, tot_map h κ₁.1, tot_dφ, lc_pow I e, BaseId.d_C, algebraMap_smul, hy1,
      hw1e1] at h1'
    exact h1'
  have e2 : (((PD.p : ℕ) : O) ^ e) • (w : W.DD T₂ × W.DD T₂).2 - W.map F (w₁ : W.DD T₁ × W.DD T₁).2
      = W.γD T₂ W.gamK (tot C₂ m) - tot C₂ m := by
    have h2 : I.Bs.lc ^ e • y2 - (fun i => (latHomOf h).f (κ₁.2 i)) = (latOf C₂).dγ m := hm2
    have h2' := congrArg (tot C₂) h2
    rw [tot_sub, tot_smul, tot_map h κ₁.2, tot_dγ, lc_pow I e, BaseId.d_C, algebraMap_smul, hy2,
      hw1e2] at h2'
    exact h2'
  obtain ⟨w₁', hw₁'⟩ : ∃ w' : ↥(W.wachCocyclesDelta T₂), (w' : W.DD T₂ × W.DD T₂) =
      (W.map F (w₁ : W.DD T₁ × W.DD T₁).1, W.map F (w₁ : W.DD T₁ × W.DD T₁).2) :=
    ⟨⟨_, map_mem_Z1DΔ F w₁⟩, rfl⟩
  have hnat := nat F w₁ w₁' hw₁'
  have hD : W.clK T₂ ((((PD.p : ℕ) : O) ^ e) • w - w₁') = 0 := by
    rw [hker]
    refine ⟨tot C₂ m, fun δ hδ => tot_Δ C₂ m δ hδ, Prod.ext ?_ ?_⟩
    · show (((PD.p : ℕ) : O) ^ e) • (w : W.DD T₂ × W.DD T₂).1 - (w₁' : W.DD T₂ × W.DD T₂).1 = _
      rw [hw₁']
      exact e1
    · show (((PD.p : ℕ) : O) ^ e) • (w : W.DD T₂ × W.DD T₂).2 - (w₁' : W.DD T₂ × W.DD T₂).2 = _
      rw [hw₁']
      exact e2
  have hD' : (((PD.p : ℕ) : O) ^ e) • W.clK T₂ w = W.clK T₂ w₁' := by
    have h0 : W.clK T₂ ((((PD.p : ℕ) : O) ^ e) • w) - W.clK T₂ w₁' = 0 :=
      (map_sub (W.clK T₂) _ _).symm.trans hD
    have hs : W.clK T₂ ((((PD.p : ℕ) : O) ^ e) • w) = (((PD.p : ℕ) : O) ^ e) • W.clK T₂ w :=
      map_smul (W.clK T₂) _ _
    rw [← hs]
    exact sub_eq_zero.1 h0
  rw [hw, ← hnat, ← hz₁e, ← map_smul] at hD'
  simp only [Formalism.WeaklyAdmissibleFiltrations.LatHom.H1map, Submodule.mkQ_apply, Submodule.mapQ_apply,
    Submodule.Quotient.eq] at hD'
  erw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hD'
  have hB : (((PD.p : ℕ) : O) ^ e) • c - F.post (z₁ : G → _) ∈ latticeCoboundaries T₂.L := hD'
  refine Submodule.mem_sup.2 ⟨F.post (z₁ : G → _), ⟨(z₁ : G → _), hz₁, rfl⟩, _, hB, ?_⟩
  abel
end Formalism.MainNotions.WachCoordinates.Br
