-- Prove2me | solution 4 for GlobalTheory.CompanionTheory.ClassFin.projFin_ratEmb_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:55.697038+00:00
-- url     : https://prove2.me/submissions/09beeee3-eb12-4946-ba94-ca6cebe484d9

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
import Definitions.hex_e5.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_OfUnfolding
import Definitions.hex_58.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleSplitSndDiagonal
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT bc UJ)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClassFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (γ : GRat σ J) :
    (GlobalTheory.AdelicU.projFin σ J (ratEmb σ J γ)).1 = bc (inclR (Af F)) γ.1 := by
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
  | (try unfold GlobalTheory.AdelicU.projFin; try unfold ratEmb; try unfold inclR; first | rfl | simp_all | ring | omega | grind | aesop)
