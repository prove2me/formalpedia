-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.curveLinks_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:59:08.725613+00:00
-- url     : https://prove2.me/submissions/69a33b0b-8278-45ea-a6f7-ea965a07f0be

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
import Theorems.hex_d3.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_CurveTies_omTied
import Theorems.hex_d3.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_CurveTies_thTied
import Theorems.hex_62.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_omLink_of_tied
import Theorems.hex_8e.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_thFree_of_tied
import Theorems.hex_8f.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_thLinkLe_of_tied
import Theorems.hex_ff.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_theta_power_of_first_layer
import Theorems.hex_15.hex_f3.Thm_Formalism_L2_Herm_HermTied_cls_nonempty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
attribute [instance] CurveObj.nf
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {O : GlobalObjF Fm} {C : ℝ} (hT : GlobalTiesF O) (hK : GlobalChoicesF O)
    (hC : GlobalClaimsF O C) (x : ℝ) (i : Fm.Ix x) :
    (∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ)) ∧
    ThFree (Fm.D x i) ∧ ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C := by
  have h3 := (hT.curve x i).thTied (hK.dataIn x i)
  have h5 := theta_power_of_first_layer (hC.curve x i).thPow
  exact ⟨⟨_, (O.K x i).delta_pow_twelve_eq_discr, omLink_of_tied ((hT.curve x i).omTied (hK.dataIn x i))⟩, thFree_of_tied h3 h5,
    ⟨_, (O.K x i).delta_pow_twelve_eq_discr, _, (O.K x i).chi, _, (hC.curve x i).cl22,
      thLinkLe_of_tied h3 h5 (fun u j hj => (O.T x i).herm.base.cls_nonempty u j hj)⟩⟩
end Formalism.L2.GlobalTheoryTheory
