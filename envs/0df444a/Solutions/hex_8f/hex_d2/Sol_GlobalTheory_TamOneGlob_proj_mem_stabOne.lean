-- Prove2me | solution 1 for GlobalTheory.TamOneGlob.proj_mem_stabOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:01:16.738966+00:00
-- url     : https://prove2.me/submissions/0a787f03-6cea-472c-8d81-724b33885202

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_da.hex_24.Thm_GlobalTheory_AdelicU_matHom_apply
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_AdelicU_mem_levelOpen_iff_latHat
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic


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
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin n → E)} (hΛ : Λ.FG) (v : HeightOneSpectrum (𝓞 F))
    (a : stabSet σ J Λ) : proj σ J v a.1.1 ∈ stabOne σ J Λ v := by
  refine ⟨?_, ?_⟩
  · rw [det_proj]
    have := GlobalTheory.Published.StrongApprox.mem_SUAdelic.1 a.1.2
    rw [matHom_apply, this, map_one]
  · exact (mem_levelOpen.1 ((mem_levelOpen_iff_latHat σ J hΛ a.1.1).2 a.2)) v
end GlobalTheory.TamOneGlob
