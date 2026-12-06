-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.rigid_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:19.163877+00:00
-- url     : https://prove2.me/submissions/5e1b5b8c-bedb-490c-a3b0-adfdea32d2ef

import Mathlib
import Definitions.hex_df.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricOf
import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (hW : WeightEx) (hT : ThetaOfCsd) (hS : SplitSat) (hG : GalStep) (hL : LocRigid) (hP : PermSub)
    (hQ : PermSat) : Rigid := by
  intro E _ _ _ n _ π hπ D D' hD hD' w
  have r : ∀ X : Datum E n, Weak π X → (pre X).Reg := fun X hX τ => (hW E n π hπ τ).imp fun lam h => hX.1 τ lam h
  obtain ⟨e, he⟩ := hL E n (pre D) (pre D') (r D hD) (r D' hD')
    (hG E n _ _ (r D hD) (r D' hD') (hT E n D) (hT E n D') (hS E n π hπ D D' hD hD'))
  refine ⟨hP E n (pre D) (pre D') e w fun i => he i w, fun B hB => ?_⟩
  obtain ⟨b, hb, hs⟩ := hQ E n (pre D) (pre D') e w (fun i => he i w) _ ⟨B, hB, rfl⟩
  exact ⟨b, hb, hs.symm⟩
end PositivityTheory.Rg.BcB.F
