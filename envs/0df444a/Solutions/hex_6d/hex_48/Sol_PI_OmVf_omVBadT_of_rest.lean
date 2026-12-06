-- Prove2me | solution 1 for PI.OmVf.omVBadT_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:36.278171+00:00
-- url     : https://prove2.me/submissions/085c308d-d31a-4975-8453-07c7db0f9c8b

import Mathlib
import Definitions.hex_db.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_ExtPHolds
import Definitions.hex_ef.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfRestX
import Theorems.hex_39.hex_2c.Thm_PI_OmVd_omVBadT_of_last
import Theorems.hex_90.hex_55.Thm_PI_OmVf_isoW_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.OmVd
open Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
theorem solution (hStd : OmVStd X ψ) (hLat : OmVLat X) (hGram : OmVGram X u')
    (hRed : ∀ v : PlX X, ((Tw u' : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal →
      RedP X.B.I.cm.sig X.B.I.J ψ v (abelian₂ X) (D.R.rS + 1 + D.R.rS) (yTup X u' v))
    (hFI : FFInertB) (hFS : FFSplitB) : OmVBadT X u' ψ := by
  exact omVBadT_of_last X u' ψ hStd hLat hGram (fun v hv => isoW_holds X u' ψ v hv) hRed hFI hFS
