-- Prove2me | solution 2 for GlobalTheory.LevelHecke.PairToLevel.exists_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:48:31.520511+00:00
-- url     : https://prove2.me/submissions/e34220da-cd8b-4f0e-aaf4-0efb6d365013

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
import Definitions.hex_7c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassLatticeSupPrimeDualLocalizationEq
import Definitions.hex_de.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalUnitaryPairToPairComponentMemLocalLevel
import Theorems.hex_34.hex_8f.Thm_GlobalTheory_LevelHecke_PairToLevel_mem_mulLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_two
import Theorems.hex_e2.hex_ef.Thm_GlobalTheory_LevelHecke_DualConj_mem_mulLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.PairToLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LevelHecke.PairToLevel
theorem _root_.solution {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime]
    (hN : ∀ a : 𝓞 E, a ∉ P → a ∉ Q → ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ ∃ b : 𝓞 E, algebraMap (𝓞 F) (𝓞 E) r = b * a)
    (g : Matrix (Fin n) (Fin n) E) (L M : Submodule (𝓞 E) (Fin n → E))
    (hP : Formalism.HermitianLatticesTheory.localization₂ P (mulLat g L) ≤ Formalism.HermitianLatticesTheory.localization₂ P M)
    (hQ : Formalism.HermitianLatticesTheory.localization₂ Q (mulLat g L) ≤ Formalism.HermitianLatticesTheory.localization₂ Q M) (z : Fin n → E) (hz : z ∈ L) :
    ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ g *ᵥ (algebraMap (𝓞 F) (𝓞 E) r • z) ∈ M := by
  obtain ⟨a, haP, haQ, hax⟩ := rlv_two P Q hP hQ (mem_mulLat g L z hz)
  obtain ⟨r, hr, b, hb⟩ := hN a haP haQ
  refine ⟨r, hr, ?_⟩
  rw [Matrix.mulVec_smul, hb, mul_smul]
  exact Submodule.smul_mem _ b hax
end GlobalTheory.LevelHecke.PairToLevel
