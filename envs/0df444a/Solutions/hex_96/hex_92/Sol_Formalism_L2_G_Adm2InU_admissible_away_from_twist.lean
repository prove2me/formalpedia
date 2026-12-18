-- Prove2me | solution 1 for Formalism.L2.G.Adm2InU.admissible_away_from_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:52.422961+00:00
-- url     : https://prove2.me/submissions/f7a7c9c1-54a1-49d8-bb4f-9369821b4957

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Theorems.hex_1f.hex_25.Thm_Formalism_L2_G_Adm2InU_period_geTU
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_4e.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_lowS_eq_lowFE
import Theorems.hex_14.hex_db.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_nuIn_mem_Sram
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_used_muAt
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
theorem _root_.solution {K : Consts} {Dx : DivX D} {T : TwForms D} {lev : LevelData D} {Xe : ErrX D} {ce : ErrC}
    (h0 : MemberChainIntegral D) (hT : TwistedPointIntegral D T) (hp0 : PeriodClassSumWeyl D) (hpT : TwistedPeriodAdmissible D Dx T)
    (hE : ErrDefs D L Xe lev K ce) (hF : L.FDef) (h : ColumnValuationAwayFromTypePrimes D L K Dx T lev Xe ce 1) :
    ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
      D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) →
      ∀ (φ : (D.div.Nu u).V), φ ∈ MramL D u →
      ∀ F ∈ (D.what₂.Mtilde (D.what₂.muAt w)).carrier, F ∈ D.what₂.V0 (D.what₂.muAt w) →
        ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u (D.what₂.muAt w) (D.jN u φ) F ∧
          (y = 0 ∨ ur D w (∑ j ∈ SizeData₂.lifts D, (L.F j w - L.E u j w)) ≤ (vAdd (D.plEq w) y : ℝ)) := by
  intro u w hw hg φ hφ F hF1 hF0
  have hc := h hF hE u w hw hg (D.what₂.muAt w) (used_muAt D w) (Dx.Qp_muAt w) _ (nuIn_mem_Sram D u w φ hφ)
  rw [lowS_eq_lowFE hE.edef u w] at hc
  have h1 := period_geTU h0 hT hp0 hpT hE.dgam u w φ _ _ (Or.inr ⟨w, rfl⟩) (Dx.Qp_muAt w) hc F hF1 hF0
  rw [show lowFE L u w + 1 * vDG D u w - vDG D u w = lowFE L u w by ring] at h1
  exact h1
end Formalism.L2.G.Adm2InU
