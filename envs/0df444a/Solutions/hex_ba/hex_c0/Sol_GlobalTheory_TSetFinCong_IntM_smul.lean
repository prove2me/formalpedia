-- Prove2me | solution 1 for GlobalTheory.TSetFinCong.IntM.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:53:37.746929+00:00
-- url     : https://prove2.me/submissions/f0b88214-c743-469e-9e7b-e1d9ce59fc36

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegerUnitSplitPlaceConjugatePrime
import Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteImageHeckeSetSplitPlaceCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
noncomputable section
open GlobalTheory GlobalTheory.TSetFinCong
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
namespace GlobalTheory.TSetFinCong
namespace IntM
theorem _root_.solution {A : Matrix (Fin n) (Fin n) (v.adicCompletion F)} (hA : IntM A) {c : v.adicCompletion F}
    (hc : Valued.v c ≤ 1) : IntM (c • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, Valuation.map_mul]; exact mul_le_one' hc (hA i j)
end IntM
end GlobalTheory.TSetFinCong
