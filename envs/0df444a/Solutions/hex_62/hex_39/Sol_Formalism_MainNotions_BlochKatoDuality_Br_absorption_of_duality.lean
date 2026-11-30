-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.absorption_of_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:08.478683+00:00
-- url     : https://prove2.me/submissions/3e317fab-9380-4e3d-98bb-661eebb4e25e

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_19.hex_ce.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_lin_lift
import Theorems.hex_8d.hex_f1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_dualS_lattice
import Theorems.hex_2d.hex_08.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_transpose
import Theorems.hex_82.hex_6b.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_lattice
import Theorems.hex_a4.hex_f1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_isDual1_flip
import Theorems.hex_e3.hex_b8.Thm_Formalism_MainNotions_BlochKatoDuality_Br_isDualLat1_flip
import Theorems.hex_ac.hex_a4.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cobO_congr
import Theorems.hex_6d.hex_42.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cup_lift
import Theorems.hex_4e.hex_d4.Thm_Formalism_MainNotions_BlochKatoDuality_Br_red_cob
import Theorems.hex_6f.hex_06.Thm_Formalism_MainNotions_BlochKatoDuality_Br_push_mem_Z1D
import Theorems.hex_cc.hex_84.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_pr
import Theorems.hex_57.hex_07.Thm_Formalism_MainNotions_BlochKatoDuality_Br_mem_integers_iff_alt
import Theorems.hex_bd.hex_0c.Thm_Formalism_MainNotions_BlochKatoDuality_Br_equivariance_defect_mem_lattice
import Theorems.hex_3e.hex_b7.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_pairing_mem_integers
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_lattice_stable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_1e.Thm_Formalism_WeaklyAdmissibleFiltrations_cocyclesFunctorial_holds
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution (hO : GoodO (Qp := Qp) LL O) (h1 : bkACore PD) (h2 : bkBCore PD)
    (h4 : cycIntCore PD) (h6 : drDualCore PD) {X U X' U' : GRep G Qp LL O}
    (PX : X.V →ₗ[LL] X'.V →ₗ[LL] LL) (PU : U.V →ₗ[LL] U'.V →ₗ[LL] LL)
    (LT : Lattice (O := O) U.ρ) (LT' : Lattice (O := O) U'.ρ) (e : ℕ)
    (hU : IsDR PD U.ρ) (hXX' : IsDual1 PD X.ρ X'.ρ PX) (hTT' : IsDualLat1 PD LT LT' PU)
    (hX : IsDR PD X.ρ) (hL : LiftAll PD X' U' e)
    (LY : Lattice (O := O) X.ρ) (φ : ↥LY.T →ₗ[O] (U.V ⧸ LT.T))
    (hφ : IsGMapD LY LT φ) (y : ↥(latticeCocycles LY)) (hy : (y : G → X.V) ∈ latticeFiniteCocycles PD LY) :
    ((PD.p : O) ^ e) • pushD LY LT φ y ∈ HfD PD LT := by
  have hopen : IsOpen (Set.range (algebraMap O LL)) := hO.2.2.2.2
  obtain ⟨L1, hL1⟩ := h4 LL O hO
  obtain ⟨ψ, hψ⟩ := exists_lin_lift LY.T LY.fg LY.span LT.T φ
  obtain ⟨ψt, hψt⟩ := exists_transpose PX hXX'.2.2.1 hXX'.2.2.2 PU ψ
  obtain ⟨hY'fg, hY'sp, -⟩ :=
    dualS_lattice PX hXX'.2.1 hXX'.2.2.1 hXX'.2.2.2 LY.T LY.fg LY.span
  obtain ⟨hLfg, hLsp⟩ := shear_lattice LT'.T LT'.fg LT'.span (dualS PX LY.T) hY'fg hY'sp ψt
  let Lb : Lattice (O := O) (prodRep U' X').ρ :=
    mkLat (A := prodRep U' X') (shear LT'.T (dualS PX LY.T) ψt)
      (shear_lattice_stable PD L1 hL1 PX PU LT LT' hXX' hTT' LY φ hφ ψ hψ ψt hψt) hLfg hLsp
  let F : LatHom Lb LT' :=
    ⟨LinearMap.fst LL U'.V X'.V, fun g x => rfl, continuous_fst, fun x hx => hx.1⟩
  have hOnto : F.Onto := fun f hf => ⟨(f, ψt f), ⟨hf, by simp⟩, rfl⟩
  have hs1 : IsSubSumOf (prodRep U' X').ρ X'.ρ U'.ρ :=
    ⟨1, 1, fun _ => LinearMap.snd LL U'.V X'.V, fun _ => LinearMap.fst LL U'.V X'.V,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun w hp hq => Prod.ext (hq 0) (hp 0)⟩
  have hs2 : IsSubSumOf U'.ρ X'.ρ U'.ρ :=
    ⟨0, 1, fun i => i.elim0, fun _ => LinearMap.id, fun i => i.elim0, fun _ _ _ => rfl,
      fun w _ hq => hq 0⟩
  have hLift := hL (prodRep U' X') U' hs1 hs2 Lb LT' F hOnto
  have hU' : IsDR PD U'.ρ := h6 LL O hO U U' PU hU hTT'.1
  have hX' : IsDR PD X'.ρ := h6 LL O hO X X' PX hX hXX'
  have hfl := isDualLat1_flip PD hTT'
  have hB := (h2 LL O hO L1 hL1 U' U LT' LT PU.flip hU' hfl).1
  have hA := (h1 LL O hO X' X PX.flip hX' (isDual1_flip PD hXX')).1
  have hc : pushD LY LT φ y ∈ divisibleCocycles LT := push_mem_Z1D hopen LY LT φ hφ y
  obtain ⟨pr, hpr⟩ := exists_pr PD hopen hfl L1 hL1
  rw [hB _ ((divisibleCocycles LT).smul_mem _ hc)]
  intro d hd
  obtain ⟨u, ⟨κ, hκ, rfl⟩, b, hb, hsum⟩ := Submodule.mem_sup.mp (hLift d hd)
  have hκT : F.post κ ∈ latticeCocycles LT' := F.post_Z1T κ hκ.1
  have hq : (Submodule.Quotient.mk (((PD.p : O) ^ e) • (⟨d, hd.1⟩ : ↥(latticeCocycles LT'))) : LatticeCohomology LT') =
      Submodule.Quotient.mk ⟨F.post κ, hκT⟩ := by
    rw [Submodule.Quotient.eq]
    show ((PD.p : O) ^ e) • d - F.post κ ∈ latticeCoboundaries LT'
    rw [← hsum]
    simpa using hb
  have key : CobO PD L1 (cupLD LT PU.flip (F.post κ) (pushD LY LT φ y)) := by
    have hκ2 : (LinearMap.snd LL U'.V X'.V) ∘ κ ∈ finiteCocycles PD X'.ρ :=
      (cocyclesFunctorial_holds G Qp K₀ K B BdR PD LL (U'.V × X'.V) X'.V (U'.ρ.prod X'.ρ) X'.ρ
        (LinearMap.snd LL U'.V X'.V) continuous_snd (fun g x => rfl) κ).2 hκ.2
    have hcob := (hA _ hκ2.1).1 hκ2 (y : G → X.V) hy.2
    refine (cobO_congr PD L1 _ _ ?_).2 (red_cob PD hopen L1 hL1 _ hcob)
    rintro ⟨g, h⟩
    have hκg : κ g ∈ shear LT'.T (dualS PX LY.T) ψt := hκ.1.2 g (Set.mem_univ g)
    have hyh : (y : G → X.V) h ∈ LY.T := y.2.2 h (Set.mem_univ h)
    rw [cup_lift PD hfl L1 hL1 (F.post κ) (pushD LY LT φ y) g h hκg.1 (ψ ((y : G → X.V) h))
      (hψ ⟨_, hyh⟩).symm]
    rw [Submodule.Quotient.eq, hL1]
    show PU (U.ρ g (ψ ((y : G → X.V) h))) (κ g).1 - PX (X.ρ g ((y : G → X.V) h)) (κ g).2 ∈ OL O LL
    have e1 : PU (U.ρ g (ψ ((y : G → X.V) h))) (κ g).1 - PX (X.ρ g ((y : G → X.V) h)) (κ g).2 =
        PU (U.ρ g (ψ ((y : G → X.V) h)) - ψ (X.ρ g ((y : G → X.V) h))) (κ g).1 -
          (PX (X.ρ g ((y : G → X.V) h)) (κ g).2 - PU (ψ (X.ρ g ((y : G → X.V) h))) (κ g).1) := by
      rw [map_sub, LinearMap.sub_apply]
      ring
    rw [e1]
    exact Submodule.sub_mem _
      (mem_integers_iff_alt.2 ((hTT'.2 _).1 hκg.1 _ (equivariance_defect_mem_lattice LY LT φ hφ ψ hψ g _ hyh)))
      (shear_pairing_mem_integers PX PU LY.T ψ ψt hψt LT'.T _ hκg _ (LY.stable g _ hyh))
  have h0 : pr ⟨pushD LY LT φ y, hc⟩ (Submodule.Quotient.mk ⟨F.post κ, hκT⟩) = 0 :=
    (hpr ⟨_, hc⟩ ⟨_, hκT⟩).2 key
  refine (hpr ⟨((PD.p : O) ^ e) • pushD LY LT φ y, (divisibleCocycles LT).smul_mem _ hc⟩ ⟨d, hd.1⟩).1 ?_
  have e2 : (⟨((PD.p : O) ^ e) • pushD LY LT φ y, (divisibleCocycles LT).smul_mem _ hc⟩ : ↥(divisibleCocycles LT)) =
      ((PD.p : O) ^ e) • ⟨pushD LY LT φ y, hc⟩ := rfl
  rw [e2, map_smul, LinearMap.smul_apply, ← map_smul, ← Submodule.Quotient.mk_smul, hq, h0]
end Formalism.MainNotions.BlochKatoDuality.Br
