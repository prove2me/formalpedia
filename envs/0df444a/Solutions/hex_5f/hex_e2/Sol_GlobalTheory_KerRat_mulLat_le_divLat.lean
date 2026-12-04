-- Prove2me | solution 1 for GlobalTheory.KerRat.mulLat_le_divLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:17:46.898231+00:00
-- url     : https://prove2.me/submissions/858928a3-37ca-49a9-b495-e842ea4c9a70

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatTermOfRatStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
noncomputable section
open GlobalTheory GlobalTheory.KerRat
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
omit [NumberField E] [StarRing E]
namespace GlobalTheory.KerRat
theorem _root_.solution {H : Type} [AddCommGroup H] [Module (𝓞 E) H] (c D : ℕ) (M : Submodule (𝓞 E) H) :
    mulLat c M ≤ divLat D M := by
  rintro _ ⟨y, hy, rfl⟩
  show (D : 𝓞 E) • ((c : 𝓞 E) • y) ∈ M
  exact M.smul_mem _ (M.smul_mem _ hy)
end GlobalTheory.KerRat
