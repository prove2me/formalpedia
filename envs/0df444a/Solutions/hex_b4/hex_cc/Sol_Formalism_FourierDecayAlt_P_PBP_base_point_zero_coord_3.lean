-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.PBP.base_point_zero_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:00:57.760085+00:00
-- url     : https://prove2.me/submissions/865b84c1-e73d-4486-9a18-afa2971435c3

import Definitions.hex_97.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadPictureEmptyWord
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution {n ρ : ℕ} (hn : 1 + ρ = n) (c : Fin ρ → ℂ) (τ : ℂ) :
    pt0 hn c τ ⟨0, by omega⟩ = τ := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pt0; try unfold omega; first | rfl | omega | ring | norm_num | simp_all | grind)
