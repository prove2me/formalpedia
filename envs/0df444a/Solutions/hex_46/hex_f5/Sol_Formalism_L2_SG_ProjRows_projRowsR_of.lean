-- Prove2me | solution 1 for Formalism.L2.SG.ProjRows.projRowsR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:03:59.344057+00:00
-- url     : https://prove2.me/submissions/66aa0d7e-5e87-4012-a94f-6935b25d9a00

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Theorems.hex_26.hex_96.Thm_Formalism_L2_SG_ProjRows_isURep_of_on
import Theorems.hex_19.hex_80.Thm_Formalism_L2_SG_ProjRows_phInf_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ProjRows
open Formalism.MainNotions.S
namespace Formalism.L2.SG.ProjRows
theorem _root_.solution (hS : SchurConv) (hC : ConvProj) (hP : ProdConv) (hR : RegUnitary) : ProjRowsR := by
  classical
  intro I μf _ _ fund hfund R hRR H _ _ σ dv w hU hF hw hL T hT
  have hloc : ∀ v, PhConv (Formalism.REAL.muG (I.ε v)) (phLoc (ε := I.ε v) (σ v) (w v) (dv v))
      (coefM (fun g : Formalism.REAL.UJ (I.ε v) => σ v (umat g)) (w v)) := fun v =>
    (hS (Formalism.REAL.UJ (I.ε v)) (Formalism.REAL.muG (I.ε v)) (H v) (fun g => σ v (umat g)) (dv v) (w v)
      (isURep_of_on (hU v)) (hF v) (hw v)).1
  obtain ⟨hint, hconv⟩ := hP (InfinitePlace I.F) (fun v => Formalism.REAL.UJ (I.ε v)) (fun v => Formalism.REAL.muG (I.ε v))
    (fun v => phLoc (ε := I.ε v) (σ v) (w v) (dv v))
    (fun v => coefM (fun g : Formalism.REAL.UJ (I.ε v) => σ v (umat g)) (w v)) hL hloc
  rw [← phInf_eq] at hint hconv
  rw [phInf_eq] at hT
  have hT' : IsOpInt (muInf I) (fun g => R (g, 1)) (phInf I σ w dv) T := by rw [phInf_eq]; exact hT
  exact hC I.Ginf (muInf I) (phInf I σ w dv) (mInf I σ w) hint hconv (I.L2 μf fund) (fun g => R (g, 1)) T
    (hR I μf fund hfund R hRR) hT'
end Formalism.L2.SG.ProjRows
