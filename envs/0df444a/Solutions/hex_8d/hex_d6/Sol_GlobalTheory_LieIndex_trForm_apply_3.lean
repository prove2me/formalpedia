-- Prove2me | solution 3 for GlobalTheory.LieIndex.trForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:58:17.500317+00:00
-- url     : https://prove2.me/submissions/f374c9fb-fa8d-405f-9f37-835830035605

import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisSpansUnitaryLieStatement
import Definitions.hex_bb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSkewHermitianRealStatement
import Definitions.hex_d9.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceIntegralOfPreservedLatticeStatement
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceFormSkewHermitianStatement
import Definitions.hex_b5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGramDetEqIndexStatement
import Definitions.hex_38.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTraceFormDetIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
open GlobalTheory GlobalTheory.LieIndex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem solution (G : Matrix (Fin r) (Fin r) E) (hG : ∀ a b, cc (G a b) = G b a) (hd : G.det ≠ 0)
    (X Y : skewSub G) : ((trForm G hG hd X Y : maximalRealSubfield E) : E) = (X.1 * Y.1).trace := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold trace; first | rfl | simp_all | ring | omega | grind | aesop)
