-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.DegZero.ptHom_refl_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:23.881052+00:00
-- url     : https://prove2.me/submissions/3aa6008d-c569-4f74-8af5-eb0f9876a8e5

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormDegZeroCocycleClosedStatement
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetMorphismExtendingTranslationStatement
import Definitions.hex_a0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphismStatement
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveCechPoincareRichChartsStatement
import Definitions.hex_83.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegZeroCocycleExistsCoboundaryOfRichBased
import Theorems.hex_b8.hex_c4.Thm_GlobalTheory_AnPer_Charts_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts GlobalTheory.AnPer.Charts.DegZero
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {K : Charts F}
namespace GlobalTheory.AnPer.Charts.DegZero
theorem _root_.solution (k : K.K) : ptHom (K.triv k) (K.le_refl k) = 𝟙 (K.triv k) :=
  hom_ext (fun c ↦ sh_refl (K.le_refl k) c) rfl
end GlobalTheory.AnPer.Charts.DegZero
