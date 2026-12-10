-- Prove2me | solution 1 for GlobalTheory.ChainOnto.transferOn_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:14:15.56502+00:00
-- url     : https://prove2.me/submissions/6460c06b-400e-4b61-a624-91324cdf9d9f

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_63.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalTransferWeilPairingInertPlacesStatement
import Definitions.hex_64.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterTransferSplitPlaceStatement
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterTransferAllFinitePlaces
import Theorems.hex_3d.hex_45.Thm_GlobalTheory_T_sphericalParameterTransfer_splitPlace
import Theorems.hex_73.hex_88.Thm_GlobalTheory_T_sphericalTransfer_weilPairing_inertPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto
namespace GlobalTheory.ChainOnto
theorem _root_.solution : GlobalTheory.Hk3.HoweUnram → ∀ D : D7, TransferOn D fun _ => True := by
  intro hH D ψ S T χS χT om hW t ht v _
  by_cases hv : IsSplit (E := D.host.E) v
  · exact GlobalTheory.T.sphericalParameterTransfer_splitPlace D ψ S T χS χT om hW t ht v hv
  · exact GlobalTheory.T.sphericalTransfer_weilPairing_inertPlaces hH D ψ S T χS χT om hW t ht v hv
end GlobalTheory.ChainOnto
