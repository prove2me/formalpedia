-- Prove2me | solution 1 for GlobalTheory.UnitResidue.exists_unit_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:01:25.792977+00:00
-- url     : https://prove2.me/submissions/399303cb-f769-4095-8dab-b1ca70957959

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Theorems.hex_c5.hex_f1.Thm_GlobalTheory_TwistChar_exists_unit_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitResidue
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
namespace GlobalTheory.UnitResidue
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ)
    (b b' k : 𝓞 E) (h : b * b' = 1 + N * k) :
    ∃ y ∈ intHat F E, ∃ y' ∈ intHat F E, ∃ w ∈ intHat F E, y * y' = 1 ∧
      y = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) + (N : RA F E) * w := by
  obtain ⟨y, w, hy⟩ := GlobalTheory.TwistChar.exists_unit_lift F E N (ratHat F E b) (ratHat F E b')
    (ratHat F E k) (by rw [← RingHom.map_mul, h, RingHom.map_add, RingHom.map_one, RingHom.map_mul, map_natCast])
  refine ⟨_, (y : intHat F E).2, _, ((y⁻¹ : (intHat F E)ˣ) : intHat F E).2, _, w.2,
    congrArg Subtype.val y.mul_inv, ?_⟩
  rw [hy]
  push_cast
  rfl
end GlobalTheory.UnitResidue
