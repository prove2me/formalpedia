-- Prove2me | solution 1 for GlobalTheory.StableRange.local_exists_isUnit_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:40:49.487033+00:00
-- url     : https://prove2.me/submissions/f194c2cb-815c-4c25-b85f-7d95ef199d48

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletion
import Theorems.hex_4c.hex_e3.Thm_GlobalTheory_StableRange_field_exists_isUnit_det
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_LFun_IsSatVecGL_of_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.StableRange
open LinearMap Module
namespace GlobalTheory.StableRange
theorem _root_.solution {R n : Type} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]
    (A S C D : Matrix n n R) (h : C * A + D * S = 1) : ∃ T : Matrix n n R, IsUnit (A + T * S).det := by
  set φ := IsLocalRing.residue R
  obtain ⟨τ, hτ⟩ := field_exists_isUnit_det (φ.mapMatrix A) (φ.mapMatrix S) (φ.mapMatrix C) (φ.mapMatrix D)
    (by rw [← map_mul, ← map_mul, ← map_add, h, map_one])
  obtain ⟨T, hT⟩ : ∃ T : Matrix n n R, φ.mapMatrix T = τ :=
    ⟨τ.map (Function.surjInv IsLocalRing.residue_surjective), by
      ext i j; exact Function.surjInv_eq _ _⟩
  refine ⟨T, IsUnit.of_map φ _ ?_⟩
  rw [RingHom.map_det, map_add, map_mul, hT]
  exact hτ
end GlobalTheory.StableRange
