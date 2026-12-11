-- Prove2me | solution 1 for GlobalTheory.FieldPair.AdjModel.formallyEtale_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T21:01:16.004699+00:00
-- url     : https://prove2.me/submissions/e08b964c-36b0-4bd6-930e-a72b706a1bc0

import Mathlib
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_13.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOnEqZeroOfEqOne
import Definitions.hex_7b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormNonneg
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_f3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOrdSubOneLeOrdWedgeDifferentials
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFreeGenOfFormallyEtale
import Theorems.hex_79.hex_c5.Thm_GlobalTheory_FieldPair_AdjModel_isUnit_of_ord_eq_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.TopForm
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.AdjModel
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.AdjModel
theorem _root_.solution {Q : Subring K} {P : Place c} (h : P.IsPrimeOf Q) :
    (incl h.1).FormallyEtale := by
  letI := (incl h.1).toAlgebra
  haveI : IsLocalization ((IsUnit.submonoid P.ring).comap (incl h.1)) P.ring := by
    rw [isLocalization_iff]
    refine ⟨fun y => y.2, fun f => ?_, fun {a b} e => ⟨1, ?_⟩⟩
    · obtain ⟨a, ha, b, hb, hb0, hbo, e⟩ := h.2 f f.2
      exact ⟨⟨⟨a, ha⟩, ⟨⟨b, hb⟩, isUnit_of_ord_eq_zero P ⟨b, h.1 b hb⟩ hb0 hbo⟩⟩, Subtype.ext e⟩
    · have : (a : K) = b := congrArg (fun z : P.ring => (z : K)) e
      rw [Subtype.ext this]
  exact Algebra.FormallyEtale.of_isLocalization ((IsUnit.submonoid P.ring).comap (incl h.1))
end GlobalTheory.FieldPair.AdjModel
