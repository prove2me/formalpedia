-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.roundAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:38.117763+00:00
-- url     : https://prove2.me/submissions/f7ab1801-ca75-484c-8ef2-7cea9da681bf

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution {R : Type} [CommRing R] (l : DomWeight n) (g : GL (Fin n) R) (f : MvPolynomial (Fin n × Fin n) R) :
    roundAct R n l g f = sqAct R n l (inside₂ R n g) f := by
  unfold roundAct sqAct Formalism.UG.dwAct detPow
  have h : Matrix.GeneralLinearGroup.det (inside₂ R n g) = (Matrix.GeneralLinearGroup.det g)⁻¹ := by
    rw [← map_inv]
    apply Units.ext
    exact Matrix.det_transpose _
  rw [h, _root_.inv_zpow', show ((inside₂ R n g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ = _ from Matrix.transpose_transpose _]
end GlobalTheory.LvT.Built.ValLat
