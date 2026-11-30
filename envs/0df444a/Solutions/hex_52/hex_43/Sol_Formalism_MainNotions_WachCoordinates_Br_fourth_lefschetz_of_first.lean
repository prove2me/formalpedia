-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.fourth_lefschetz_of_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:44.190237+00:00
-- url     : https://prove2.me/submissions/a6faa812-1a72-4106-8357-adda332e82c5

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Theorems.hex_1f.hex_23.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br___q_7fcfc0d3e902
import Theorems.hex_73.hex_fa.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_____ne_77d9baa4710b
import Theorems.hex_e0.hex_f0.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_qP__ne_673cd099e2be
import Theorems.hex_5f.hex_83.Thm_Formalism_MainNotions_WachCoordinates_Br_unit_desc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
variable [IsDomain O]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hR : Ring9 W) (hγ : W.gamK = W.gam) : (baseIdOf hR).Bs.E4 := by
  have hR' : Ring9 W := hR
  obtain ⟨-, -, -, -, -, -, ⟨w, hw⟩, -⟩ := hR'
  have hw0 : IsUnit ((w : LetA O n) 0) :=
    w.isUnit.map (Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) 0)
  have e : Polynomial.aeval W.π₀₁ (Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)) = qP₁ W := by
    rw [qP₁, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast]
  have key : W.γ₀ W.gamK W.π₀₁ - W.π₀₁ = (w : LetA O n) 0 * (W.π₀₁ * qP₁ W) := by
    have h0 : W.γ₀ W.gam W.π₀₁ - W.π₀₁ = (w : LetA O n) 0 * W.π₀₁ *
        Polynomial.aeval W.π₀₁ (Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)) := by
      first
        | exact congrFun hw 0
        | simpa [Formalism.BasicNotions.LocWach.γA, Formalism.BasicNotions.letγ, Formalism.BasicNotions.LocWach.π₀, Formalism.MainNotions.DeltaInvariantLattices.Eat] using
            congrFun hw 0
    rw [hγ, h0, e, mul_assoc]
  have hγX : ιOf hR ((baseIdOf hR).Bs.γ PowerSeries.X) = W.γ₀ W.gamK W.π₀₁ := by
    show ιOf hR (liftOf hR (comΔ_γ W.gamK) PowerSeries.X) = _
    rw [ι_liftOf, ιOf_X]
  have hc : ιOf hR (PowerSeries.X * (baseIdOf hR).Bs.q) = W.π₀₁ * qP₁ W := by
    rw [map_mul, ιOf_X, ι_q]
  obtain ⟨u, hu⟩ := unit_desc hR
    (b := ιOf hR ((baseIdOf hR).Bs.γ PowerSeries.X - PowerSeries.X))
    (c := ιOf hR (PowerSeries.X * (baseIdOf hR).Bs.q)) hw0 (ιOf_inv hR _) (ιOf_inv hR _)
    (by rw [hc]; exact mul_ne_zero (π₀₁_ne hR) (qP₁_ne hR))
    (by rw [map_sub, hγX, ιOf_X, hc, key])
  show ∃ e : (PowerSeries O)ˣ, (baseIdOf hR).Bs.γ PowerSeries.X =
    PowerSeries.X * (1 + (e : PowerSeries O) * (baseIdOf hR).Bs.q)
  refine ⟨u, ιOf_inj hR ?_⟩
  have hr : ιOf hR (PowerSeries.X * (1 + (u : PowerSeries O) * (baseIdOf hR).Bs.q)) =
      W.π₀₁ * (1 + (w : LetA O n) 0 * qP₁ W) := by
    rw [map_mul, map_add, map_one, map_mul, hu, ιOf_X, ι_q]
  rw [hγX, hr]
  linear_combination key
end Formalism.MainNotions.WachCoordinates.Br
