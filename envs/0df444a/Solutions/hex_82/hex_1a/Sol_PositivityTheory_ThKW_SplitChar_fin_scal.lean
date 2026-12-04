-- Prove2me | solution 1 for PositivityTheory.ThKW.SplitChar.fin_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:26.694369+00:00
-- url     : https://prove2.me/submissions/26731f71-d455-48c5-a001-b19dd0423aa3

import Mathlib
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_1f.hex_57.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsMore
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b8.hex_fc.Thm_GlobalTheory_SplitCharTrivial_map_scal
import Theorems.hex_0f.hex_ca.Thm_GlobalTheory_SplitCharTrivial_tmul_scal
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitCharTrivial GlobalTheory.SplitIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
namespace PositivityTheory.ThKW.SplitChar
theorem _root_.solution (e : Af F) (x : E) :
    finPartF F E (1 + (1 - fj E e) * (incAF F E x - 1)) = 1 + (1 - e) ⊗ₜ[F] (x - 1) :=
  (map_scal (finPartF F E) (fj E e) (incAF F E x)).trans (tmul_scal e x)
end PositivityTheory.ThKW.SplitChar
