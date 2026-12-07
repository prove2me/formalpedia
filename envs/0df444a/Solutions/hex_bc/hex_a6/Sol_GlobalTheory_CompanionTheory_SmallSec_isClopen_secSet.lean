-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallSec.isClopen_secSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:23.552726+00:00
-- url     : https://prove2.me/submissions/0315737b-fc84-461d-bc70-4fdd19453f88

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfIsStd
import Theorems.hex_df.hex_75.Thm_GlobalTheory_CompanionTheory_SmallSec_isClopen_ball

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SmallSec
theorem _root_.solution (m : ℕ) : IsClopen (secSet F m) := by
  have e : ∀ i j, Continuous fun X : Matrix (Fin 2) (Fin 3) F => X i j :=
    fun i j => continuous_id.matrix_elem i j
  have hb : ∀ (n : ℤ) (f : Matrix (Fin 2) (Fin 3) F → F), Continuous f →
      IsClopen {X | f X ∈ valBall F n} :=
    fun n f hf => (isClopen_ball n).preimage hf
  exact (hb _ _ ((e 0 0).sub continuous_const)).inter <|
    (hb _ _ (e 0 1)).inter <| (hb _ _ (e 1 0)).inter <|
    (hb _ _ ((e 1 1).sub continuous_const)).inter <| (hb _ _ (e 0 2)).inter (hb _ _ (e 1 2))
end GlobalTheory.CompanionTheory.SmallSec
