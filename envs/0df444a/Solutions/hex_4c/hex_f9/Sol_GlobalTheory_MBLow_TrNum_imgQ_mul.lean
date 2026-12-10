-- Prove2me | solution 1 for GlobalTheory.MBLow.TrNum.imgQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:38.469002+00:00
-- url     : https://prove2.me/submissions/6477b04c-3ef3-476c-a88e-012c7f01fad7

import Mathlib
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_6d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataValuesIsoTransportFormsLevelsFam
import Theorems.hex_c4.hex_0f.Thm_GlobalTheory_MBLow_TrNum_img_mul
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.TrNum
variable {O O' : Type} [CommRing O] [CommRing O'] {f : O →+* O'} {N : NumD O} {N' : NumD O'} (I : NumD.Hom f N N')
namespace GlobalTheory.MBLow.TrNum
theorem _root_.solution {k : ℕ} (p q : N.QT k) : imgQ I (p * q) = imgQ I p * imgQ I q :=
  Subtype.ext (Prod.ext (congrArg Multiplicative.ofAdd (map_add I.e p.1.1.toAdd q.1.1.toAdd)) (img_mul I p.1.2 q.1.2))
end GlobalTheory.MBLow.TrNum
