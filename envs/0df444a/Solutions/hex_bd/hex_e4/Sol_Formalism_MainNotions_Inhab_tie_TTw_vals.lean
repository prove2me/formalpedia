-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_TTw_vals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:58:49.799516+00:00
-- url     : https://prove2.me/submissions/5529acff-215c-43da-b781-d127b2785446

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_40.hex_3b.Thm_Formalism_MainNotions_Inhab_TTP_subset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (w : D.what₂.places.Pl) :
    ((tieWeightData L0 X0 K dr len hw hg hu).TTw w).image (fun t : D.host.TT => (t : D.R.A).val) =
      (G.TTP X0 K (G.aL L0) (G.bL L0) (D.what₂.places.resChar w)).image Formalism.HC.Frame.A.val := by
  have h : ((tieWeightData L0 X0 K dr len hw hg hu).TTw w).map (Function.Embedding.subtype _) =
      G.TTP X0 K (G.aL L0) (G.bL L0) (D.what₂.places.resChar w) :=
    Finset.subtype_map_of_mem (TTP_subset L0 X0 K _ _ _)
  rw [← h, Finset.map_eq_image, Finset.image_image]
  rfl
end Formalism.MainNotions.Inhab
