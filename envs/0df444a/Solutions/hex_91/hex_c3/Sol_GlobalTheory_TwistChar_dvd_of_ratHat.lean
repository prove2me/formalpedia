-- Prove2me | solution 1 for GlobalTheory.TwistChar.dvd_of_ratHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:53:31.493545+00:00
-- url     : https://prove2.me/submissions/fed3e026-affa-410e-88cb-515d4dfaeaac

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_40.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdeal
import Theorems.hex_98.hex_67.Thm_GlobalTheory_AdIdem_mem_range_of_one_tmul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistChar
open GlobalTheory.AdLat GlobalTheory.AdLat.RootNear
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TwistChar
theorem _root_.solution (N : ℕ) (hN : 0 < N) (a : 𝓞 E) (w : intHat F E) (h : ratHat F E a = (N : intHat F E) * w) :
    ∃ a', a = (N : 𝓞 E) * a' := by
  have hN' : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  let r : E →ₐ[F] RA F E := Algebra.TensorProduct.includeRight
  have h1 : r a = (N : RA F E) * w := by
    have := congrArg Subtype.val h
    push_cast at this
    exact this
  have h2 : r ((N : E)⁻¹ * a) = w := by
    rw [map_mul, h1, ← mul_assoc, ← map_natCast r, ← map_mul, inv_mul_cancel₀ hN', map_one, one_mul]
  obtain ⟨a', ha'⟩ := GlobalTheory.AdIdem.mem_range_of_one_tmul_mem F E (x := (N : E)⁻¹ * a) (by
    change r _ ∈ _
    rw [h2]; exact w.2)
  refine ⟨a', IsFractionRing.injective (𝓞 E) E ?_⟩
  rw [map_mul, ha', map_natCast, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]
end GlobalTheory.TwistChar
