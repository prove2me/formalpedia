-- Prove2me | solution 1 for Formalism.L2.G.Adm2InU.admissible_level_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:43:25.1915+00:00
-- url     : https://prove2.me/submissions/b31bf13c-5d17-40e3-baa6-a39907a2e74e

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Theorems.hex_02.hex_2b.Thm_Formalism_L2_G_Adm2InU_admissible_at_twist_places
import Theorems.hex_58.hex_e4.Thm_Formalism_L2_G_Adm2InU_atG_coreU
import Theorems.hex_7b.hex_bd.Thm_Formalism_L2_G_Adm2InU_admissible_at_generator_places
import Theorems.hex_1e.hex_15.Thm_Formalism_L2_G_Adm2InU_admissible_off_twist_places
import Theorems.hex_96.hex_92.Thm_Formalism_L2_G_Adm2InU_admissible_away_from_twist
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ff.hex_f9.Thm_Formalism_MainNotions_LocalQuadraticParts_valuation_bound_of_unrounded
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_7d.hex_37.Thm_Formalism_MainNotions_WeightDegreeSizes_gainLe_of_fills
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Adm2InU
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.G.Adm2InU
theorem _root_.solution {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
    {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {C : ℝ}
    (h0 : MemberChainIntegral D) (hT : TwistedPointIntegral D T) (hp0 : PeriodClassSumWeyl D) (hpT : TwistedPeriodAdmissible D Dx T)
    (hS : Serv D L X Y K c Dx T lev Xe ce C) (hE : ErrDefs D L Xe lev K ce) (hET : LevelPrimeSizes D L)
    (ht : Ties9 D L X Y c) (hSd : c.NuServedDef X Y K) (hNT : NuAtTDef D L) (hN : NuInM D L)
    (hGI : ServedHasModel X K) (hF : ∀ w, ParametersFill X K w)
    (hcs : ∀ p : ℕ, p.Prime → IsCs D p → p ∈ L.drop) (hG : LevelPrimeCoprimeStabiliser D)
    (h5 : ∀ u, product_first_zeroth_parts.Conclusion5Sharp D u) (h5T : ∀ u, TwistedColumnBoundAtT Dx T u) {C1 : ℝ}
    (hCL : UsedTuplesBoundByConstant D L Xe C1) (hSg : SgAtG D L Xe C1) (hlin : PerColSmul D) :
    L2BoundAlt D L ∧ FourthComplement D L := by
  constructor
  · refine Formalism.MainNotions.LocalQuadraticParts.valuation_bound_of_unrounded D L ?_
    intro u w φ hφ F hF1 hF0
    by_cases hw : D.what₂.places.resChar w = (D.mem u).A.T
    · exact admissible_at_twist_places h0 hT hp0 hpT hE.dgam hET hNT hG h5 h5T u w hw φ hφ F hF1 hF0
    · by_cases hg : D.what₂.places.resChar w ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ)
      · have hi : ∃ i : Fin 2, D.what₂.places.resChar w = D.host.g i := by
          rcases Finset.mem_insert.1 hg with h | h
          · exact ⟨0, h⟩
          · exact ⟨1, Finset.mem_singleton.1 h⟩
        obtain ⟨i, hi⟩ := hi
        exact admissible_at_generator_places hCL hSg hN hlin u w i hi hw φ hφ F hF1
      · exact admissible_off_twist_places h0 hT hp0 hpT hE ht hSd hN hGI (gainLe_of_fills hF hcs) hS.2.1 u w hw hg φ hφ F hF1 hF0
  · intro u w hw φ hφ F hF1 hF0
    by_cases hg : D.what₂.places.resChar w ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ)
    · have hi : ∃ i : Fin 2, D.what₂.places.resChar w = D.host.g i := by
        rcases Finset.mem_insert.1 hg with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, Finset.mem_singleton.1 h⟩
      obtain ⟨i, hi⟩ := hi
      exact atG_coreU hCL hSg u w i hi hw φ hφ F hF1
    · exact admissible_away_from_twist h0 hT hp0 hpT hE ht.fdef hS.2.2 u w hw hg φ hφ F hF1 hF0
end Formalism.L2.G.Adm2InU
