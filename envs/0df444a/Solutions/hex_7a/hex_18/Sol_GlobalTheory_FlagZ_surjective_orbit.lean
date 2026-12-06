-- Prove2me | solution 1 for GlobalTheory.FlagZ.surjective_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:39.401289+00:00
-- url     : https://prove2.me/submissions/02dd7391-a0a0-40c1-bba7-0f478e255995

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjective
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_FlagZ_mem_range_orbit_of_specializes
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open IsLocalRing
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
namespace GlobalTheory.FlagZ
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)),
    Function.Surjective (orbit a l) := by
  intro ι κ _ _ N a l y
  have hd : DenseRange (orbit a l) := (orbit a l).denseRange
  have hη := (genericPoint_spec (Sp (GLRing ι N))).image (orbit a l).continuous
  rw [Set.image_univ, hd.closure_range] at hη
  exact mem_range_orbit_of_specializes a l _ y (hη.specializes (Set.mem_univ y))
end GlobalTheory.FlagZ
