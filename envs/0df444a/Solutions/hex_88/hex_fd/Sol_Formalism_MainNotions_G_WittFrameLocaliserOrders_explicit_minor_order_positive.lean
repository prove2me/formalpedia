-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.explicit_minor_order_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:24:22.901135+00:00
-- url     : https://prove2.me/submissions/0151c1dd-3b22-4644-ab0d-f821e75f9424

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_24.hex_b6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bk_shift
import Theorems.hex_60.hex_aa.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bk_vanish1
import Theorems.hex_98.hex_bf.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bk_Arow_low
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (S : UniformizedDVR p O) (hrk : r ≤ k) (hn : Even n') (Fr : Frames n' r)
    (g : Matrix (Fin k) (Fin k) (WF p n')) {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hg' : IsGLW g')
    (s : Fin n') (hs : Even s.val) (hA : RowsEvenTopsBefore Fr (s.val : ℤ)) (c : Fin k) :
    ordGe p n' O S.w n' r g' (firstKeyMinor p O Fr hrk g (s.val : ℤ) c) 1 := by
  have hlow : ∀ l : ℕ, 0 ≤ Arow Fr (s.val : ℤ) l + (n' : ℤ) * r := fun l => by
    have h1 := bk_Arow_low Fr (s.val : ℤ) l
    have h2 : (r : ℤ) * n' = (n' : ℤ) * r := mul_comm _ _
    have h3 : (0 : ℤ) ≤ s.val := by positivity
    omega
  have hs0 : 0 ≤ (s.val : ℤ) + (n' : ℤ) * r := by positivity
  have hK : firstKeyMinor p O Fr hrk g (s.val : ℤ) c =
      (Matrix.of fun l c' : Fin (r + 1) =>
        xg p n' O n' g ((Fin.cons (s.val : ℤ) (fun l : Fin r => Arow Fr (s.val : ℤ) l.val) : Fin (r + 1) → ℤ) l)
          ((Fin.snoc (Fin.castLE hrk) c : Fin (r + 1) → Fin k) c') ^
          p ^ (((s.val : ℤ) + (n' : ℤ) * r).toNat -
            (((Fin.cons (s.val : ℤ) (fun l : Fin r => Arow Fr (s.val : ℤ) l.val) : Fin (r + 1) → ℤ) l) +
              (n' : ℤ) * r).toNat)).det := by
    unfold firstKeyMinor
    refine congrArg Matrix.det (Matrix.ext fun l c' => ?_)
    have hexp : ∀ l : Fin r, rowPowerExponent p Fr (s.val : ℤ) l.val =
        p ^ (((s.val : ℤ) + (n' : ℤ) * r).toNat - (Arow Fr (s.val : ℤ) l.val + (n' : ℤ) * r).toNat) := fun l => by
      unfold rowPowerExponent
      congr 1
      have h1 := hlow l.val
      have h2 := (hA l.val l.2).2.2
      omega
    refine Fin.cases ?_ (fun i => ?_) l <;> refine Fin.lastCases ?_ (fun j => ?_) c' <;>
      simp [Formalism.CountingSumsFrames.borderedMatrix, hexp]
  show InWj S.w (subst p n' O S.w n' r g' (firstKeyMinor p O Fr hrk g (s.val : ℤ) c)) 1
  rw [hK]
  refine bk_vanish1 S hrk hn g hg hg' _ ?_ (fun l =>
    (((Fin.cons (s.val : ℤ) (fun l : Fin r => Arow Fr (s.val : ℤ) l.val) : Fin (r + 1) → ℤ) l) +
      (n' : ℤ) * r).toNat) ?_ _ ?_ _
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using (Int.even_coe_nat _).2 hs
    · simpa using (hA i.val i.2).1
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using bk_shift n' (s.val : ℤ) r hs0
    · simpa using bk_shift n' (Arow Fr (s.val : ℤ) i.val) r (hlow i.val)
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simp
    · have h1 := hlow i.val
      have h2 := (hA i.val i.2).2.2
      simp only [Fin.cons_succ]
      omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
