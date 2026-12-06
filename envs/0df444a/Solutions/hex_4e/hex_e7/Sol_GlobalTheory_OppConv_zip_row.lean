-- Prove2me | solution 1 for GlobalTheory.OppConv.zip_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:19.256707+00:00
-- url     : https://prove2.me/submissions/572b75b3-d084-4dfc-8341-61f08be943f8

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.OppConv
open GlobalTheory.FlipRun GlobalTheory.RowClaim
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {X Y : Node}
namespace GlobalTheory.OppConv
theorem _root_.solution {S S' S'' : Arrow T → Type} (f : ∀ a, S a → S' a → S'' a) (j : ℕ) : ∀ (n : ℕ) (d : ∀ i : Fin n, S (.right i j))
    (d' : ∀ i : Fin n, S' (.right i j)), Path.Fam.zip f (rowFam j n d) (rowFam j n d') = rowFam j n fun i => f _ (d i) (d' i)
  | 0, _, _ => rfl
  | n + 1, d, d' => by
      show (Path.Fam.zip f (rowFam j n fun i => d i.castSucc) (rowFam j n fun i => d' i.castSucc), f _ (d (Fin.last n)) (d' (Fin.last n))) = _
      rw [solution f j n]
      rfl
end GlobalTheory.OppConv
