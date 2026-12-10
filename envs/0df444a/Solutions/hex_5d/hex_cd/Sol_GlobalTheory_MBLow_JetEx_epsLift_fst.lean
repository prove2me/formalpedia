-- Prove2me | solution 1 for GlobalTheory.MBLow.JetEx.epsLift_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:45.316109+00:00
-- url     : https://prove2.me/submissions/153b993d-2851-4ba4-88c2-4c4b1015d9a6

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_64.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationSectionFirstPower
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantsJetsLocalDomain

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
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.JetEx
open TrivSqZeroExt
variable {W : Type} [CommRing W]
namespace GlobalTheory.MBLow.JetEx
theorem _root_.solution {A : Over (Sp W)} [GrpObj A] (u : epsR W ⟶ A) :
    epsLift u ≫ (fst (baseOver (Sp W)) A).left = (epsR W).hom := by
  rw [epsLift, ← Over.comp_left, lift_fst]; rfl
end GlobalTheory.MBLow.JetEx
