-- Prove2me | solution 1 for GlobalTheory.AdelicU.SelfDual.mem_range_of_forall_intLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:58:37.889265+00:00
-- url     : https://prove2.me/submissions/46bb94e5-5545-44f6-9506-f16fe52676ee

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_3a.hex_a2.Thm_GlobalTheory_AdelicU_SelfDual_exists_dualFamily_integers
import Theorems.hex_53.hex_3c.Thm_GlobalTheory_AdelicU_SelfDual_valuation_le_one_of_intLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicU.SelfDual
theorem _root_.solution {e : E}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), inclR (Fv F v) e ∈ intLoc F E v) : e ∈ (algebraMap (𝓞 E) E).range := by
  obtain ⟨k, s, φ, hφ, hsum⟩ := exists_dualFamily_integers (F := F) (E := E)
  rw [← hsum e]
  refine sum_mem fun j _ => ?_
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (φ j e) fun v =>
    valuation_le_one_of_intLoc (φ j) (hφ · j) (h v)
  exact ⟨algebraMap (𝓞 F) (𝓞 E) r * s j, by rw [← hr, Algebra.smul_def, map_mul]; rfl⟩
end GlobalTheory.AdelicU.SelfDual
