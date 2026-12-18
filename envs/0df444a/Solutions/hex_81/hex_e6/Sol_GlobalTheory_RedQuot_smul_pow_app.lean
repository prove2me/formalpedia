-- Prove2me | solution 1 for GlobalTheory.RedQuot.smul_pow_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:17:46.46667+00:00
-- url     : https://prove2.me/submissions/dbfc8524-c88e-4ded-a781-c9a513aafa90

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
import Theorems.hex_30.hex_34.Thm_GlobalTheory_PDivGroup_natCast_smul_id_app


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RedQuot
open WithConv Coalgebra Bialgebra
namespace GlobalTheory.RedQuot
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] (G : PDivGroup p O) (k n : ℕ) (a : G.A n) :
    Hom.app (((p : ℤ_[p]) ^ k) • 𝟙 G) n a = mulBy O (G.A n) (p ^ k) a := by
  rw [← Nat.cast_pow, natCast_smul_id_app]
end GlobalTheory.RedQuot
