-- Prove2me | solution 1 for GlobalTheory.RowTie.Model.exists_not_mono0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:47:51.069765+00:00
-- url     : https://prove2.me/submissions/af854963-db87-459a-b7cd-1d8bf6d95fb4

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.RowTie.Model
theorem _root_.solution (T : WDTie N A) (w : PlE H) : ∃ a : A.LP w, ¬ A.mono0 a ∧ A.tempered a ∧ A.lpDim a = 2 := by
  refine ⟨(T.e w).symm (WD.lpSp _ 2), ?_, ?_, ?_⟩
  · rw [T.mono0, Equiv.apply_symm_apply]; exact WD.not_mono0_lpSp le_rfl
  · rw [T.tempered, Equiv.apply_symm_apply]; exact WD.tempered_lpSp 2
  · rw [← T.dim, Equiv.apply_symm_apply]; exact WD.lpDim_lpSp 2
end GlobalTheory.RowTie.Model
