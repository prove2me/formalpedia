-- Prove2me | solution 1 for GlobalTheory.NilLie.cen_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:03:22.172767+00:00
-- url     : https://prove2.me/submissions/a4a08e92-3a9e-4770-8da1-3d0aa57326b1

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
import Theorems.hex_68.hex_a1.Thm_GlobalTheory_NilLie_perp_add
import Theorems.hex_09.hex_38.Thm_GlobalTheory_NilLie_cT_sub
import Theorems.hex_ea.hex_5d.Thm_GlobalTheory_NilLie_skew_eq
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_NilLie_nil_neg
import Theorems.hex_5d.hex_4f.Thm_GlobalTheory_CoverRadiiEq_skew_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLie
open GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {s : K →+* K} {J : Matrix (Fin n) (Fin n) K}
  {W : Submodule K (Fin n → K)}
namespace GlobalTheory.NilLie
theorem _root_.solution {a b : Matrix (Fin n) (Fin n) K} (ha : InNil s J W a) (hb : InNil s J W b) :
    InCen s J W (a * b - b * a) := by
  have h0 : ∀ u ∈ perpSet s J W, (a * b - b * a) *ᵥ u = 0 := fun u hu => by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha.2.2.2 _ (hb.2.2.1 _ hu),
      hb.2.2.2 _ (ha.2.2.1 _ hu), sub_zero]
  refine ⟨⟨(GlobalTheory.CoverRadiiEq.skew_iff s J _).1 ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩, h0⟩
  · rw [cT_sub, cT_mul, cT_mul, sub_mul, mul_assoc, mul_assoc, skew_eq ha, skew_eq hb, mul_neg, mul_neg,
      ← mul_assoc, ← mul_assoc, skew_eq ha, skew_eq hb]
    noncomm_ring
  · rw [sub_eq_add_neg, add_mulVec, ← neg_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact perp_add (ha.2.1 _) ((nil_neg hb).2.1 _)
  · rw [h0 u hu]; exact W.zero_mem
  · rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha.2.2.2 u hu, hb.2.2.2 u hu, mulVec_zero,
      mulVec_zero, sub_zero]
end GlobalTheory.NilLie
