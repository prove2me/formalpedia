-- Prove2me | solution 1 for GlobalTheory.EtaForm.Model.exists_etaValAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:54:39.983444+00:00
-- url     : https://prove2.me/submissions/c962bbf1-3e11-4285-b7ab-ec74a0e2f86e

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_a8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatFullLinearLevelStructure
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_d0.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PowEqOneOfIsFullLev
import Theorems.hex_06.hex_45.Thm_GlobalTheory_EtaForm_Model_exists_isFullLev
import Theorems.hex_ff.hex_10.Thm_GlobalTheory_EtaForm_Model_exists_isNullVal
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_38.hex_57.Thm_GlobalTheory_framedPoint_baseChange_laws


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
open GlobalTheory GlobalTheory.EtaForm GlobalTheory.EtaForm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.EtaForm.Model
theorem _root_.solution (hL : Laws) {R : ℕ} (hR : Odd R) {J : Type} [Fintype J] {n : ℕ} (cf : J → ℤ)
    (x : J → Fin n → LatMod Dw (R ^ 4)) {K : Type} [Field K] [IsAlgClosed K] [Algebra c.F K] (y : FrPt Xo c K) :
    ∃ v, EtaValAt Xo c R cf x y v := by
  obtain ⟨ev, hev, ht⟩ := exists_isFullLev Xo c (pow_pos hR.pos 4) y
  have : ∀ q, ∃ w, IsNullVal Xo c (R ^ 2) y (ev q) w := fun q =>
    exists_isNullVal Xo c hL hR.pow y (ev q) (by rw [← pow_mul]; exact (ht _).2 ⟨q, rfl⟩)
  choose w hw using this
  exact ⟨_, K, inferInstance, inferInstance, AlgHom.id _ _, y, ev, w,
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    (GlobalTheory.framedPoint_baseChange_laws E H Dw l Xo c).1 K y, hev, hw, rfl⟩
end GlobalTheory.EtaForm.Model
