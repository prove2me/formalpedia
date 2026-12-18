-- Prove2me | solution 1 for GlobalTheory.Ord2.CobConj.sm_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:03:38.690124+00:00
-- url     : https://prove2.me/submissions/80f32b37-809e-4fb2-8a47-d91afc7596f0

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondIffRhoOfGoodPoint
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_14.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapPadicIntLeOne
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependent
import Theorems.hex_c4.hex_86.Thm_GlobalTheory_Ord2_CobConj_sm_add
import Theorems.hex_de.hex_2f.Thm_GlobalTheory_Ord2_CobConj_sm_neg
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ca.hex_18.Thm_GlobalTheory_RealWeil_Osc_sm_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CobConj
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.CobConj
theorem _root_.solution {n : ℕ} {a b : Fin 2 → Qbar l} (ha : Sm n a) (hb : Sm n b) : Sm n (a - b) := by
  rw [sub_eq_add_neg]; exact sm_add ha (sm_neg hb)
end GlobalTheory.Ord2.CobConj
