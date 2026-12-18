-- Prove2me | solution 1 for Formalism.L2.G.Adm2InU.atG_coreU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:32.480809+00:00
-- url     : https://prove2.me/submissions/b6b8c559-e8b5-4cb9-bcf7-e4c6af1fb2c1

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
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
theorem _root_.solution {Xe : ErrX D} {C1 : ℝ} (hCL : UsedTuplesBoundByConstant D L Xe C1) (hS : SgAtG D L Xe C1) :
    ∀ u (w : D.what₂.places.Pl) (i : Fin 2), D.what₂.places.resChar w = D.host.g i → D.what₂.places.resChar w ≠ (D.mem u).A.T →
      ∀ φ : (D.div.Nu u).V, φ ∈ MramL D u → ∀ F ∈ (D.what₂.Mtilde (D.what₂.muAt w)).carrier,
        ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u (D.what₂.muAt w) (D.jN u φ) F ∧
          (y = 0 ∨ ur D w (∑ j ∈ SizeData₂.lifts D, (L.F j w - L.E u j w)) ≤ (vAdd (D.plEq w) y : ℝ)) := by
  intro u w i hg hT φ hφ F hF
  obtain ⟨y, hy, hv⟩ := hCL i w hg u hT (D.what₂.muAt w) (Or.inr ⟨w, rfl⟩) φ hφ F hF
  refine ⟨y, hy, hv.imp_right fun hb => ?_⟩
  have hs := hS i w hg u hT
  have he : (0 : ℝ) < D.what₂.places.ramIdx w := by
    first
      | exact_mod_cast D.what₂.places.ramIdx_pos w
      | exact_mod_cast Nat.pos_of_ne_zero (D.what₂.places.ramIdx_ne_zero w)
      | exact_mod_cast D.what₂.places.ram_pos w
      | positivity
  unfold ur
  unfold LiftErrorLocal.vG at hb
  rw [le_div_iff₀ he] at hb
  have hm := mul_le_mul_of_nonneg_left hs he.le
  linarith
end Formalism.L2.G.Adm2InU
