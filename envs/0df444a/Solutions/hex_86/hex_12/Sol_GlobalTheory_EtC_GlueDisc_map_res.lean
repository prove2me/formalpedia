-- Prove2me | solution 1 for GlobalTheory.EtC.GlueDisc.map_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:08.180227+00:00
-- url     : https://prove2.me/submissions/528e299d-9c54-40ae-afd8-f27d56255933

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GlueDisc
namespace GlobalTheory.EtC.GlueDisc
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') {V W : Scheme.{0}} (h : W ⟶ V) {k : ℕ} (a : Sx E k V) :
    Sx.map f (Sx.res h a) = Sx.res h (Sx.map f a) :=
  ConcreteCategory.congr_hom ((f.app (op (SimplexCategory.mk k))).naturality h.op) a
end GlobalTheory.EtC.GlueDisc
