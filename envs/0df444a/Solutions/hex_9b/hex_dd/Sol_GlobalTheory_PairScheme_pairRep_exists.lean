-- Prove2me | solution 1 for GlobalTheory.PairScheme.pairRep_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:31:50.111135+00:00
-- url     : https://prove2.me/submissions/62202373-c493-4f7a-a331-b0174e34dd53

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIota
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_b8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentative
import Theorems.hex_73.hex_84.Thm_GlobalTheory_ExtensionMul_exists_represents_pow
import Theorems.hex_80.hex_29.Thm_GlobalTheory_IotaExists_iota_existsUnique
import Theorems.hex_55.hex_75.Thm_GlobalTheory_PairScheme_exists_pairRep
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.PairScheme
open GlobalTheory.TorusModel GlobalTheory.TorsionFormCompare
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {Gt : Over (Sp R)} [GrpObj Gt]
  {Φ : ∀ T, (T ⟶ Gt) ≃ GtPt D T}
theorem solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y : P.D.toPre.X,
    ∃ (N : Over W.toScheme) (p₀ : QkPtW P.D.toPre W ψW k N), PairRep ψW k y N p₀ := by
  intro E _ _ _ H R _ _ _ _ hR t P W hW hp ψW k hk y
  have := hR.1
  obtain ⟨Gt, _, _, Φ, hΦ, -, -, h⟩ := GlobalTheory.ExtensionMul.exists_represents_pow R P.D.toPre
  obtain ⟨_, _, _⟩ := h k hk
  exact exists_pairRep hΦ ψW hk y fun T => GlobalTheory.IotaExists.iota_existsUnique E H R hR t P W hW hp ψW k hk T y
