-- Prove2me | solution 1 for GlobalTheory.T.exists_generators_mem_completedLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:29.494204+00:00
-- url     : https://prove2.me/submissions/acd6fe89-8820-4379-bd19-f38a3a610545

import Mathlib
import Definitions.hex_f1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsGeneratorsMemCompletedLatticeIff
import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_ec.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsGeneratorsMemCompletedLatticeIffStatement
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_OverCompare_exists_generators_mem_latS_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (k : ℕ) (Λ : Submodule (𝓞 E) (Fin k → E)), Module.Finite (𝓞 E) Λ → ∃ (m : ℕ) (l : Fin m → Fin k → E), (∀ j, l j ∈ Λ) ∧ ∀ (R : Type) [CommRing R] [Algebra F R] (S₂ : Subring R) (u : Fin k → E ⊗[F] R), u ∈ latS (F := F) R (tensInt (F := F) R (intOE E) S₂) Λ ↔ ∃ t : Fin m → R, (∀ j, t j ∈ S₂) ∧ u = fun i => ∑ j, l j i ⊗ₜ[F] t j := by
  first | exact @GlobalTheory.OverCompare.exists_generators_mem_latS_iff | exact GlobalTheory.OverCompare.exists_generators_mem_latS_iff | (intros; apply GlobalTheory.OverCompare.exists_generators_mem_latS_iff <;> assumption)
end _root_.GlobalTheory.T
