-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.fstHom_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:04.006976+00:00
-- url     : https://prove2.me/submissions/144797c3-8900-439c-a2b4-bd5a07c4ee2c

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_4b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SxProdIsoHomSnd
import Definitions.hex_bd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSheafProjBundleCochainPresheafEtale
import Theorems.hex_f2.hex_19.Thm_GlobalTheory_EtC_sxPair_fst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EtC.sxPair_fst



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
open CupSpec
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {n : ℤ}
namespace GlobalTheory.EtC.CotSheaf
theorem _root_.solution {U W : Scheme.{0}} {E : Spc} {p : ℕ} (v : W ⟶ U) (b : Sx E p W) :
    fstHom (sxPair (schSx v p) b) = v := sxPair_fst _ _
end GlobalTheory.EtC.CotSheaf
