-- Prove2me | solution 1 for GlobalTheory.KerT.UK.exists_dn_of_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:00.681353+00:00
-- url     : https://prove2.me/submissions/e15b7643-9888-483e-8174-700ad12d4649

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_47.hex_ba.Thm_GlobalTheory_KerT_UK_mem_dnN_at
import Theorems.hex_33.hex_10.Thm_GlobalTheory_KerT_UK_exists_f_one
import Theorems.hex_c1.hex_07.Thm_GlobalTheory_KerT_UK_hom_smul
import Theorems.hex_0f.hex_45.Thm_GlobalTheory_KerT_UK_up_at
import Theorems.hex_9e.hex_e2.Thm_GlobalTheory_KerT_UK_up_at_ne
import Theorems.hex_de.hex_86.Thm_GlobalTheory_KerT_UK_up_f_ne
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_KerT_UK_up_f
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_60.hex_9e.Thm_Formalism_L2_Col_Deco_IsDn_isUp
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_Col_Deco_up_f
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
variable {P : ST} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
  {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd : d.Ok) (hd' : d'.Ok) {x : HomE E a b}
include hP hP' hq hq2 hd hd'
namespace GlobalTheory.KerT.UK
theorem _root_.solution {d₁ : Deco E b ST SG'} (h₁ : d'.IsUp P q d₁) (r₁ : Rel d d₁ x) :
    ∃ d₀ : Deco E a ST SG, d₀.Ok ∧ d₀.IsUp P q d ∧ Rel d₀ d' x := by
  classical
  have hx : ∀ y ∈ localization₂ P.1.asIdeal (d.dnN P), x y ∈ d'.at P.1 := fun y hy => by
    obtain ⟨m1, m2⟩ := (mem_dnN_at hd P hP.ne y).1 hy
    rw [up_at hP' hq hq2 hd' h₁, (r₁ P y m1).2]
    exact ⟨(r₁ P y m1).1, m2⟩
  let f₀ : Sp E a → 𝓞 E ⧸ P.1.asIdeal := fun y => if y ∈ localization₂ P.1.asIdeal (d.dnN P) then d'.f P (x y) else 0
  have hone : ∀ e ∈ d.N, d.f P e = 1 → q • e ∈ d.dnN P ∧ f₀ (q • e) = 1 := fun e he hfe => by
    have m1 : q • e ∈ d.dnN P := (le_sup_left : d.kerAt P ≤ d.dnN P) (hd.smul_mem_kerAt P hq he)
    refine ⟨m1, ?_⟩
    simp only [f₀, if_pos (le_locP _ _ m1)]
    rw [hom_smul, ← up_f h₁ (r₁ P e (le_locP _ _ he)).1, (r₁ P e (le_locP _ _ he)).2, hfe]
  have hok : (d.dn P f₀).Ok := by
    refine hd.dn P hP (fun y hy z hz => ?_) (fun c y hy => ?_) (fun y hy => if_neg hy) ?_
    · simp only [f₀, if_pos hy, if_pos hz, if_pos (add_mem hy hz)]
      rw [map_add, hd'.f_add P _ (hx y hy) _ (hx z hz)]
    · simp only [f₀, if_pos hy, if_pos (Submodule.smul_mem _ c hy)]
      rw [hom_smul, hd'.f_smul P c _ (hx y hy)]
    · obtain ⟨e, he, hfe⟩ := exists_f_one hd P
      exact ⟨_, (hone e he hfe).1, by rw [(hone e he hfe).2]; exact one_ne_zero⟩
  have hf : (d.dn P f₀).f P = f₀ := by simp [Deco.dn]
  have hup : (d.dn P f₀).IsUp P q d :=
    Deco.IsDn.isUp hok hd hP hq hq2 ⟨by rw [hf], fun e he hfe => by rw [hf]; exact (hone e he hfe).2⟩
  refine ⟨_, hok, hup, fun Q y hy => ?_⟩
  by_cases hQ : Q = P
  · subst hQ
    have hy' : y ∈ localization₂ Q.1.asIdeal (d.dnN Q) := hy
    rw [hf]
    exact ⟨hx y hy', (if_pos hy').symm⟩
  · rw [up_at_ne hP hq hq2 hok hup hQ] at hy
    rw [up_at_ne hP' hq hq2 hd' h₁ hQ, up_f_ne h₁ hQ, up_f_ne hup hQ]
    exact r₁ Q y hy
end GlobalTheory.KerT.UK
