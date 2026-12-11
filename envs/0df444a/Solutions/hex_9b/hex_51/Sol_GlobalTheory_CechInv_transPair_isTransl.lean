-- Prove2me | solution 1 for GlobalTheory.CechInv.transPair_isTransl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:57.912854+00:00
-- url     : https://prove2.me/submissions/aaf432a9-e436-43aa-aa27-10fae736c9a3

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {J : Type}
namespace GlobalTheory.CechInv
theorem _root_.solution (P : GPt A) (v : epsR K ⟶ A) :
    IsTransl (algebraMap K P.B) P.x v (transPair P v ≫ μ[A].left) :=
  ⟨_, _, rfl, rfl, by rw [transPair, ← Over.comp_left]; rfl⟩
end GlobalTheory.CechInv
