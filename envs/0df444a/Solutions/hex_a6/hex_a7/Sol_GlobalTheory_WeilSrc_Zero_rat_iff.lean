-- Prove2me | solution 1 for GlobalTheory.WeilSrc.Zero.rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:06:35.727326+00:00
-- url     : https://prove2.me/submissions/a281f680-3315-421d-a6df-0ae5a0262735

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Theorems.hex_5a.hex_5d.Thm_GlobalTheory_WeilSrc_Zero_eqv_symm_apply
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f6.hex_a9.Thm_GlobalTheory_MixModel_ratL_eq
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.WeilSrc
variable {D : D7}
open GlobalTheory.WeilSrc.Zero
variable {S S₀ : HSp D} (d : HypDec S S₀ 0) {T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.WeilSrc.Zero
theorem _root_.solution (x : WO S T) : (eqv d T).symm x ∈ ratL T S₀ ↔ x ∈ ratL T S := by
  rw [ratL_eq, ratL_eq, eqv_symm_apply]
  constructor
  · intro hx
    have := ratMx_mul hx (rat_mem d.q0)
    rwa [show rat d.q0 = d.p0 from rfl, Matrix.mul_assoc, witt_decomposition_zero_section_embed_eq_one, Matrix.mul_one] at this
  · intro hx
    exact ratMx_mul hx (rat_mem d.i₀)
end GlobalTheory.WeilSrc.Zero
