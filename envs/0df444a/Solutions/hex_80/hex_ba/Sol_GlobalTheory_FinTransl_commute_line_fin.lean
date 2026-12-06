-- Prove2me | solution 1 for GlobalTheory.FinTransl.commute_line_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:23:46.919383+00:00
-- url     : https://prove2.me/submissions/51282bd1-3d4c-4573-bd20-45d77cc0d9d7

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFiniteTranslate
import Theorems.hex_25.hex_96.Thm_GlobalTheory_AdelicU_commute_embArch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.IdTorus GlobalTheory.GLTwoHecke
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut (IsMaxCpt)
open GlobalTheory.StdPar
noncomputable section
open GlobalTheory GlobalTheory.FinTransl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.FinTransl
theorem _root_.solution {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) (t : ℝ) {y : GAd σ J}
    (hy : y ∈ finPts σ J) : Commute (γ t) y := by
  obtain ⟨w, τ, Z, -, h⟩ := hγ
  obtain ⟨x, e, -⟩ := h t
  rw [e]; exact commute_embArch σ J x (mem_finPts_iff_forall.1 hy w)
end GlobalTheory.FinTransl
