-- Prove2me | solution 1 for UpperTheory.Gal.Int.Cong.lacunaryBaseWeight_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:04.990118+00:00
-- url     : https://prove2.me/submissions/c89c166b-0639-4b80-aad4-27bea3ec8c13

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_LacunaryBaseWeightAntitone
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {l : ℕ} [Fact l.Prime]
namespace UpperTheory.Gal.Int.Cong
theorem _root_.solution (a : ℕ) : Antitone (mu0 a) := fun _ _ h =>
  neg_le_neg (pow_le_pow_right₀ (by omega) h)
end UpperTheory.Gal.Int.Cong
