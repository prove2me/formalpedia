-- Prove2me | solution 1 for UpperTheory.V.K.generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:13.436689+00:00
-- url     : https://prove2.me/submissions/a2f8c1e8-81a9-4275-bd05-b9ecf187cc94

import Definitions.hex_37.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardRed
import Definitions.hex_8b.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensCard
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ChiTriv
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaDualCard
import Definitions.hex_11.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
import Definitions.hex_bd.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardH2QuotientLeSha
import Definitions.hex_e3.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_PrimeLe
import Definitions.hex_b4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumGens
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_2e.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumFin
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Reduction
import Theorems.hex_77.hex_a2.Thm_UpperTheory_V_K_card_mod_le
import Theorems.hex_13.hex_4b.Thm_UpperTheory_V_K_numGens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K
variable (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (D : LData L Ω l) (hL : IsTotallyComplex L) (hμ : HasMuQ l L)
include hP hF hT hL hμ
namespace UpperTheory.V.K
theorem _root_.solution (e : ℤ) :
    Real.log (Nat.card (H2 (zlTw D (e + 1)) ⧸ lpow l (H2 (zlTw D (e + 1))) 1)) ≤
      4 * (Module.finrank ℚ L : ℝ) * Real.log (2 * ((discr L).natAbs : ℝ)) * Real.log l :=
  numGens l L _ (card_mod_le hP hF hT D hL hμ e)
end UpperTheory.V.K
