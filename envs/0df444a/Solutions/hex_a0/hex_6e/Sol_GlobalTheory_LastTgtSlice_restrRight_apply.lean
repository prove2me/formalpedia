-- Prove2me | solution 1 for GlobalTheory.LastTgtSlice.restrRight_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:43:00.542759+00:00
-- url     : https://prove2.me/submissions/958fa3cb-3366-4636-893b-d89d39f513d3

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_37.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroSourceTensorColumnProduct
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSBExtFunEqHalfInd
import Definitions.hex_1d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OfTensColMem
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositi
import Definitions.hex_e2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSliceLineSumEqIntertwinerImage
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd withRow)
open GlobalTheory.FinPl.ExtZero (colFun rowFun)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastTgtSlice
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LastTgtSlice
theorem _root_.solution {m n m' n' m'' n'' : ℕ} (r : Mx D m n ≃+ Mx D m' n' × Mx D m'' n'') (h : Mx D m' n' → ℂ)
    (T' : (Mx D m n → ℂ) →ₗ[ℂ] (Mx D m n → ℂ)) (x : Mx D m' n') (Φ : Mx D m'' n'' → ℂ) (y : Mx D m'' n'') :
    restrRight r h T' x Φ y = T' (fun t => h (r t).1 * Φ (r t).2) (r.symm (x, y)) := rfl
end GlobalTheory.LastTgtSlice
