-- Prove2me | solution 1 for GlobalTheory.TamOneGlob.congRel_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:01:18.504658+00:00
-- url     : https://prove2.me/submissions/2b385510-e6f2-4277-b4d3-af43d1ac56e3

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOneGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.TamOneGlob
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (𝔞 : Ideal (𝓞 E)) :
    Equivalence (congRel σ J Λ v 𝔞) where
  refl x z _ := by rw [sub_self, Matrix.zero_mulVec]; exact zero_mem _
  symm {x y} h z hz := by rw [← neg_sub, Matrix.neg_mulVec]; exact neg_mem (h z hz)
  trans {x y w} h1 h2 z hz := by
    have := add_mem (h1 z hz) (h2 z hz)
    rwa [← Matrix.add_mulVec, sub_add_sub_cancel] at this
end GlobalTheory.TamOneGlob
