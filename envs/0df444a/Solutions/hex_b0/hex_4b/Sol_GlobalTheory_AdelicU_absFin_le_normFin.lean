-- Prove2me | solution 1 for GlobalTheory.AdelicU.absFin_le_normFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:42:20.761127+00:00
-- url     : https://prove2.me/submissions/0fec9d96-e0d0-47dc-b692-cf325426c069

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.AdelicU
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] (y : Matrix m n (Fv F v ⊗[F] E)) (i : m) (j : n) :
    absFin F v (y i j) ≤ normFin F v y := (normFin_le_iff F v).1 le_rfl i j
end GlobalTheory.AdelicU
