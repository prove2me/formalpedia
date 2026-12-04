-- Prove2me | solution 1 for PositivityTheory.ThKR.gram_adMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:54:59.604626+00:00
-- url     : https://prove2.me/submissions/31c017eb-dc2a-480a-b083-aaa74f2a1a53

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_e6.hex_85.Thm_PositivityTheory_ThKR_map_cT_inclR
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_35.hex_05.Thm_GlobalTheory_Orb_continuous_infEmb
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv continuous_infEmb)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKR
theorem _root_.solution {a b : ℕ} (P : Matrix (Fin n) (Fin a) E) (Q : Matrix (Fin n) (Fin b) E) :
    Formalism.UG.cT (sigR (AF F) σ) (adMat F P) * JR (F := F) (AF F) J * adMat F Q = (Formalism.UG.cT (σ : E →+* E) P * J * Q).map (inclR (F := F) (AF F)) := by
  rw [Matrix.map_mul, Matrix.map_mul, map_cT_inclR]
  rfl
end PositivityTheory.ThKR
