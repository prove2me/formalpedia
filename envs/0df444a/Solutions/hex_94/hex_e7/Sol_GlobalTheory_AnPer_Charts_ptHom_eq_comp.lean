-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.ptHom_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:01:32.544652+00:00
-- url     : https://prove2.me/submissions/4386b97d-4676-41ba-8720-fba66c48ec6e

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsParameterFunctionOfFibreDerivZero
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetMorphismExtendingTranslationStatement
import Definitions.hex_a0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphismStatement
import Definitions.hex_e5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantCochainOneConstOnDegree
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
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
namespace GlobalTheory.AnPer.Charts
theorem _root_.solution (K : Charts F) {m : Λ} {k : K.K} (T : K.Obj) (e : K.le m T.k k) :
    ptHom T e = ptHom (K.triv T.k) e ≫ ptHom T (K.le_refl T.k) :=
  hom_ext (fun c ↦ show T.ρ (sh e c) = T.ρ (sh (K.le_refl T.k) (sh e c)) by rw [sh_refl]) (add_zero m).symm
end GlobalTheory.AnPer.Charts
