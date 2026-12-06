-- Prove2me | solution 1 for GlobalTheory.StdPar.exists_haar_leviOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:44:12.180779+00:00
-- url     : https://prove2.me/submissions/5f3dfeca-b2ca-420b-baad-6515e9bcc864

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Theorems.hex_04.hex_66.Thm_GlobalTheory_StdPar_isClosed_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ComplexConjugate
open GlobalTheory GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable (X Y : Matrix (Fin n) (Fin r) E) (S : Finset (Fin r))
variable {σ J X Y}
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
include h hJ hW
namespace GlobalTheory.StdPar
theorem _root_.solution : ∃ (μ : Measure (leviOne σ J X Y S)) (𝓕 : Set (leviOne σ J X Y S)), μ.IsHaarMeasure ∧
    IsFundamentalDomain ((ratPts σ J).subgroupOf (leviOne σ J X Y S)) 𝓕 μ :=
  haveI := (isClosed_levi S h hJ hW).2.locallyCompactSpace
  ⟨Measure.haar, _, inferInstance, GlobalTheory.AutomorphicL2Unitary.isFundamentalDomain_stdDom _ _⟩
end GlobalTheory.StdPar
