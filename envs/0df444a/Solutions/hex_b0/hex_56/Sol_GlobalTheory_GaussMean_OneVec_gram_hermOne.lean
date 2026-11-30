-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.gram_hermOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:45:50.340485+00:00
-- url     : https://prove2.me/submissions/1d36dfed-fc7d-43ad-ad87-4c88f0644330

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Theorems.hex_09.hex_db.Thm_GlobalTheory_GaussMean_OneVec_sigR_hR
import Theorems.hex_dd.hex_48.Thm_GlobalTheory_GaussMean_OneVec_hermOne_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]
variable [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.GaussMean.OneVec
theorem _root_.solution (h : IsCMExt F E σ) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J)
    (X : Fin 1 → Fin M → R ⊗[F] E) : gramR R σ J X = (hermOne R h (qR R σ J (X 0))).1 := by
  ext a b
  rw [hermOne_val R h, Subsingleton.elim a 0, Subsingleton.elim b 0]
  exact (fixed_eq R h (sigR_hR R h hJ (X 0))).symm
end GlobalTheory.GaussMean.OneVec
