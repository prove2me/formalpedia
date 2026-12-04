-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.nice_vec_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:17:44.701096+00:00
-- url     : https://prove2.me/submissions/d00c854a-05c4-4f9e-ae47-171d6ac9d711

import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Definitions.hex_11.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGInt
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Theorems.hex_1e.hex_b2.Thm_Formalism_FourierDecayAlt_P_PBG_nice_of_cpt
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {S : Type} [Fintype S] (Bs : B.RealPlaceData k ρ Wp Wq) {x : S → B.Mat k ρ → (Wq →L[ℂ] Wp)}
    (h : ∀ a, KB.CptCoef Bs (x a)) : ∃ ε, ∀ a, JC.NiceCoef Bs ε (x a) := by
  classical
  have hx : ∀ a, KB.CptCoef Bs (x a) := h

  choose εf hεf using fun a => (hx a).2.2
  by_cases hS : Nonempty S
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty εf, fun a => ?_⟩
    obtain ⟨ε', hε'⟩ := nice_of_cpt Bs (hx a)
    refine ⟨hε'.1, hε'.2.1, fun g hg hne => ?_⟩
    exact (Finset.inf'_le _ (Finset.mem_univ a)).trans ((hεf a).2 g hg hne)
  · refine ⟨0, fun a => (hS ⟨a⟩).elim⟩
end Formalism.FourierDecayAlt.P.PBG
