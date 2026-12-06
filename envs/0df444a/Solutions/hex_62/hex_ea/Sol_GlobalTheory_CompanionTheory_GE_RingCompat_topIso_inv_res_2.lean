-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.RingCompat.topIso_inv_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:25.290672+00:00
-- url     : https://prove2.me/submissions/cb86f358-3a61-44c9-83f7-4396b2bd5bab

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_a1.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatible
import Theorems.hex_41.hex_45.Thm_GlobalTheory_CompanionTheory_GE_RingCompat_topIso_inv_res_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.RingCompat
attribute [local instance] algebraOfOver
namespace GlobalTheory.CompanionTheory.GE.RingCompat
theorem _root_.solution {X : Scheme.{0}} (V : X.Opens) (c : Γ(X, ⊤)) :
    V.topIso.inv (X.presheaf.map (homOfLE le_top : V ⟶ ⊤).op c) = V.ι.appTop c :=
  ConcreteCategory.congr_hom (topIso_inv_res_hom V) c
end GlobalTheory.CompanionTheory.GE.RingCompat
