-- Prove2me | solution 1 for Formalism.MainStatements.NFTie.transfer_operator_cbar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:44:46.857151+00:00
-- url     : https://prove2.me/submissions/a6bbff8b-8296-4cfe-9040-ef52568b03f2

import Definitions.hex_d6.hex_56.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_NFTieProv
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
import Theorems.hex_88.hex_d2.Thm_Formalism_MainStatements_NFTie_tr_opmul
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_9d.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc
import Theorems.hex_97.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_coordE_vcb
import Theorems.hex_fd.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_inv_coordQ_apply
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
variable (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
  (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π')
include hpl hk he
namespace Formalism.MainStatements.NFTie
theorem _root_.solution (l : Fin P.r) (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') :
    tr P Bs e (X.op l 5 Φ) = MA.actA P (MA.cbiA P (MA.DQ P) l) (tr P Bs e Φ) := by
  rw [MA.cbiA, actA_sc]
  exact tr_opmul hpl hk he X l 5 (fun c => (star (c l))⁻¹) (fun _ _ _ => rfl) (Ring.inverse (MA.coordQ (M.vcb l)))
    (fun q => by
      rw [inv_coordQ_apply _ (fun x hx => by rw [coordE_vcb]; exact (star_ne_zero).2 (hx.1 _)), coordE_vcb]) Φ
end Formalism.MainStatements.NFTie
