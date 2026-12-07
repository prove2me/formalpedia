-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Vf.star_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:35:10.563276+00:00
-- url     : https://prove2.me/submissions/aef395bd-a294-48e9-82e4-4d65771716ad

import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Theorems.hex_da.hex_8f.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_star_psiAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_StdVacuum_psi_eq_psiLoc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Cone.Vf
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {a : AF F} (ha : At (evFin F v) a) : star (ψ a) = ψ (-a) := by
  have hn : At (evFin F v) (-a) := fun u hu => by rw [smul_neg, ha u hu, neg_zero]
  rw [GlobalTheory.StdVacuum.psi_eq_psiLoc ψ v a ha, GlobalTheory.StdVacuum.psi_eq_psiLoc ψ v _ hn, map_neg]
  exact star_psiAt hψ _
end PositivityTheory.ThKG.Loc.Cone.Vf
