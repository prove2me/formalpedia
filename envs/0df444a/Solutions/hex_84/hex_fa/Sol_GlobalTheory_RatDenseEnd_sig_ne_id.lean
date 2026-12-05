-- Prove2me | solution 1 for GlobalTheory.RatDenseEnd.sig_ne_id
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:39:12.845984+00:00
-- url     : https://prove2.me/submissions/2ba4adbc-edc9-4ccc-8f44-b43049ce863a

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints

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
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatDenseEnd
theorem solution (D : D7) : D.sp.cm.sig ≠ AlgHom.id D.host.F D.host.E := by
  intro h
  have hall : ∀ a : D.host.E, a ∈ (algebraMap D.host.F D.host.E).range := fun a =>
    (D.sp.cm.fixed a).1 (by have := congrArg (fun φ => φ a) h; simpa [CMData.sig, starRingEnd_apply] using this)
  have hbot : (⊥ : Subalgebra D.host.F D.host.E) = ⊤ := by
    ext a
    simp only [Algebra.mem_top, iff_true, Algebra.mem_bot]
    obtain ⟨b, hb⟩ := hall a
    exact ⟨b, hb⟩
  have := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 hbot
  rw [D.sp.cm.deg2] at this
  norm_num at this
