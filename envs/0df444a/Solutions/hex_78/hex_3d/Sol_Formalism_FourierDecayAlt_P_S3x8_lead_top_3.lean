-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.S3x8.lead_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:21.679795+00:00
-- url     : https://prove2.me/submissions/4f1f217f-aba9-4628-a2f1-b2e00962ac97

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_3a.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CentreBlockStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x8
open Matrix Finset
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isUpUni_inv isUpUni_one isUpUni_det isLowUni_det)
open Formalism.FourierDecayAlt.S3
variable {A F : Type} [CommRing A] [CommRing F]
theorem solution {r : ℕ} (M : Matrix (Fin r) (Fin r) A) : lead M r le_rfl = M.det := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold lead; try unfold le_rfl; try unfold M.det; first | rfl | simp_all | ring | omega | grind | aesop)
