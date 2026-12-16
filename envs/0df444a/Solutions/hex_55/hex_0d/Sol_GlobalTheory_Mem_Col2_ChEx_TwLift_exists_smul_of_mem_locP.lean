-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ChEx.TwLift.exists_smul_of_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:20:12.497024+00:00
-- url     : https://prove2.me/submissions/c7b9a67f-8cc6-485a-ae33-34faf58051b9

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_80.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReduction
import Definitions.hex_9d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepPointGivenReductionsCosets
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_63.hex_57.Thm_GlobalTheory_CharVal_MaxV_mem_locP
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChEx GlobalTheory.Mem.Col2.ChEx.TwLift
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.ChEx.TwLift
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {v : Sp E n}
    (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N) : ∃ l : E, ∃ x ∈ N, v = l • x := by
  obtain ⟨s, hs, h⟩ := (mem_locP P N v).1 hv
  have hs0 : s ≠ 0 := fun e => hs (e ▸ P.asIdeal.zero_mem)
  have hs1 : algebraMap (𝓞 E) E s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hs0
  refine ⟨(algebraMap (𝓞 E) E s)⁻¹, s • v, h, ?_⟩
  rw [← algebraMap_smul E s v, inv_smul_smul₀ hs1]
end GlobalTheory.Mem.Col2.ChEx.TwLift
