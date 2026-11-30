-- Prove2me | solution 1 for GlobalTheory.EtC.GlueDisc.mk_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:52:33.714559+00:00
-- url     : https://prove2.me/submissions/e6626376-5c68-4140-93da-c1d5ae565e1a

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
import Theorems.hex_3a.hex_04.Thm_GlobalTheory_EtC_GlueDisc_pairE_apply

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
theorem _root_.solution {A B : Spc} {k : ℕ} {V : Scheme.{0}} (a : Sx A k V) (b : Sx B k V) : Sx.map prod.snd (mk a b) = b := by
  have h := (pairE A B k V).apply_symm_apply (a, b)
  rw [pairE_apply] at h
  exact congrArg Prod.snd h
end GlobalTheory.EtC.GlueDisc
