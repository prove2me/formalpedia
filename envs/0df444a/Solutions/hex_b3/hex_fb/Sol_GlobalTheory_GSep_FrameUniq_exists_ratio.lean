-- Prove2me | solution 1 for GlobalTheory.GSep.FrameUniq.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:43:55.850757+00:00
-- url     : https://prove2.me/submissions/009a4116-9872-4091-8b35-745a38fd1b8a

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_61.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_YKThNeZero
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorsionFrameUnique
import Theorems.hex_bb.hex_02.Thm_GlobalTheory_NormalUnique_exists_frame_ratio
import Theorems.hex_31.hex_fc.Thm_GlobalTheory_ThetaPoint_exists_frame_ratio
import Theorems.hex_09.hex_16.Thm_GlobalTheory_UT_CoefBasic_exists_frame_ratio
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.FrameUniq
variable {R : Type} [CommRing R] [IsDomain R] {F : Type} [Field F] [Algebra (FractionRing R) F] {D : DegPre R}
namespace GlobalTheory.GSep.FrameUniq
theorem _root_.solution {b b' : TF (R := R) F ⟶ D.P.A} (h : b' = b) {w : Frm D F 1 b} {w' : Frm D F 1 b'}
    (hw : w.IsGen) (hw' : w'.IsGen) : ∃ c : F, c ≠ 0 ∧ ∀ z J, Good D.P.L z J →
      (val w' (𝟙 _) z J).val = cst F z c * (val w (𝟙 _) z J).val := by
  subst h
  exact exists_frame_ratio hw hw'
end GlobalTheory.GSep.FrameUniq
