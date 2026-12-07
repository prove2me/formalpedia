-- Prove2me | solution 2 for GlobalTheory.FullRankOnto.blkGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:53:01.332697+00:00
-- url     : https://prove2.me/submissions/b1919325-dfed-459d-87c7-ea0b20dc622a

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaStdMaxParab
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
local notation "Yo" => GlobalTheory.FullRankCoinv.Y0 k n d
theorem solution (hnd : n ≤ d) (g : GL (Fin n) k) :
    (blkGL hnd g).val = reindex (blkEquiv hnd) (blkEquiv hnd) (fromBlocks 1 0 0 g.val) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
