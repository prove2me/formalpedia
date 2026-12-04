-- Prove2me | solution 1 for UpperTheory.Gal.NearKilling.word_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:25.574899+00:00
-- url     : https://prove2.me/submissions/01c3869c-b6b6-4d0a-9c20-a45b57e0289b

import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_LimitEig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong
open UpperTheory UpperTheory.Gal UpperTheory.Gal.NearKilling
variable {k Γ I : Type} [Field k] [Group Γ] {a c : ℕ}
namespace UpperTheory.Gal.NearKilling
theorem _root_.solution (ρ : Γ →* GL (Fin a) k) : word ρ [] = 1 := rfl
end UpperTheory.Gal.NearKilling
