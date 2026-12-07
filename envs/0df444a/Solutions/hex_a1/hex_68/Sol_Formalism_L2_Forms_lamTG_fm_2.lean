-- Prove2me | solution 2 for Formalism.L2.Forms.lamTG_fm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:57.954264+00:00
-- url     : https://prove2.me/submissions/e0c713db-5236-443c-8cc6-aef66fae1549

import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
theorem solution (u : D.what₂.Word) (i : ℕ) : lamTG (D.fm u) i = lamT u i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
