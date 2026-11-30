-- Prove2me | solution 1 for Formalism.L2.SG.Count.finDim_HH_of_conC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:31.39483+00:00
-- url     : https://prove2.me/submissions/d0115dab-7f60-4e83-b4fc-a3279151ebc8

import Definitions.hex_c6.hex_49.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures
import Definitions.hex_d2.hex_7a.Def_Formalism_FlagUnipotentLattices_FinalTr
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Theorems.hex_62.hex_18.Thm_Formalism_L2_SG_Count_finDim_of_conC
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_db.hex_61.Thm_Formalism_L2_SG_RowsDef_finiteDimensional_HH_of_eHom
import Theorems.hex_64.hex_61.Thm_Formalism_MainNotions_OnePlaceEstimates_GapAndSizeRange_toC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Count
open MeasureTheory NumberField
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.SG
namespace Formalism.L2.SG.Count
theorem _root_.solution (hB : RowsDef.RowsBij) (B : RowsAut) (dv : InfinitePlace B.I.F → ℝ)
    (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v)) (hIrr : ∀ v, IsIrredOn (UJset (B.I.ε v)) (B.σ v))
    (hF : ∀ v, IsFdeg (Formalism.REAL.muG (B.I.ε v)) (B.σ v) (dv v)) (hw : ∀ v, ‖B.w v‖ = 1)
    (hint : ∀ v, Integrable (ProjRows.phLoc (ε := B.I.ε v) (B.σ v) (B.w v) (dv v)) (Formalism.REAL.muG (B.I.ε v)))
    (T : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund)
    (hT : ProjRows.IsOpInt (ProjRows.muInf B.I) (fun g => B.R (g, 1)) (ProjRows.phInf B.I B.σ B.w dv) T)
    {b h c : ℝ} (hC : (toC B b h).ConC c) (hD : 0 < (toC B b h).Ds) (hη : eta (toC B b h) c < 1) :
    FiniteDimensional ℂ (RowsDef.HHB B T) := by
  obtain ⟨hinj, hran⟩ := hB B.I B.μf B.fund B.fund_spec B.R B.R_spec B.e B.Re B.Re_spec B.H B.σ dv B.w
    hU hIrr hF hw hint T hT B.Hs B.σs B.tens B.tens_spec
  have : FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) := finDim_of_conC (toC B b h) hC hD hη
  exact RowsDef.finiteDimensional_HH_of_eHom hinj hran
end Formalism.L2.SG.Count
