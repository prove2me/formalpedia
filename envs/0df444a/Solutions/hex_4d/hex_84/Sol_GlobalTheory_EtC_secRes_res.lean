-- Prove2me | solution 1 for GlobalTheory.EtC.secRes_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:08.92564+00:00
-- url     : https://prove2.me/submissions/cc9b3000-2563-480b-b5f7-24f25e2f016b

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC
open CupSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution {F : Shv R} {U V W : Scheme.{0}} (g : V ⟶ U) (g' : W ⟶ V) (b : Sec F U) :
    Sec.res g' (Sec.res g b) = Sec.res (g' ≫ g) b := by
  rw [Sec.res, Sec.res, Sec.res, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
end GlobalTheory.EtC
