-- Prove2me | solution 1 for GlobalTheory.HtOrth.quotHeight_orthDec_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:39:26.419116+00:00
-- url     : https://prove2.me/submissions/802c8f60-fc26-42f0-94c1-e76f0ffa575b

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_e5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLeStatement
import Definitions.hex_5d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePowStatement
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightOrthogonalSumComparable
import Theorems.hex_b1.hex_73.Thm_GlobalTheory_HtOrth_of_sizes
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_79.hex_33.Thm_GlobalTheory_T_adelicVectorSize_seen_orthogonalSummand_le
import Theorems.hex_74.hex_e5.Thm_GlobalTheory_T_le_adelicVectorSizeProduct_mul_unitaryQuotientHeight_pow
import Theorems.hex_9d.hex_2e.Thm_GlobalTheory_T_unitaryAdelicHeight_orthogonalEmbedding_le_pow
import Theorems.hex_79.hex_65.Thm_GlobalTheory_T_unitaryQuotientHeight_le_of_no_short_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.HtOrth
namespace GlobalTheory.HtOrth
theorem _root_.solution : ∀ (D : D7) (S A B : HSp D) (o : OrthDec S A B), ∃ (C : ℝ) (a : ℕ), ∀ h,
    quotHeight A h ≤ C * quotHeight S (o.emb (h, 1)) ^ a ∧ quotHeight S (o.emb (h, 1)) ≤ C * quotHeight A h ^ a :=
  of_sizes GlobalTheory.T.unitaryQuotientHeight_le_of_no_short_vector GlobalTheory.T.le_adelicVectorSizeProduct_mul_unitaryQuotientHeight_pow GlobalTheory.T.adelicVectorSize_seen_orthogonalSummand_le GlobalTheory.T.unitaryAdelicHeight_orthogonalEmbedding_le_pow
end GlobalTheory.HtOrth
