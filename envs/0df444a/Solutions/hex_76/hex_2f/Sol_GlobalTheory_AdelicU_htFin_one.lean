-- Prove2me | solution 1 for GlobalTheory.AdelicU.htFin_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:37:21.929804+00:00
-- url     : https://prove2.me/submissions/dfce797d-1b0c-4b14-8613-8a5f46a2d9f8

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AdelicU_normFin_one_le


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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.AdelicU
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : htFin F v (1 : GL (Fin n) (Fv F v ⊗[F] E)) = 1 :=
  htOf_eq_one.2 ⟨normFin_one_le F v, normFin_one_le F v⟩
end GlobalTheory.AdelicU
