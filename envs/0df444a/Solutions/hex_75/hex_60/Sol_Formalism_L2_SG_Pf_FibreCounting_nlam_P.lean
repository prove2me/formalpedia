-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.nlam_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:25:39.529584+00:00
-- url     : https://prove2.me/submissions/76d945f2-b1e4-494b-8e0e-c2b00530363a

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Definitions.hex_bc.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PerpIffOrth
import Theorems.hex_7b.hex_6f.Thm_Formalism_L2_SG_Pf_FibreCounting_perp_iff_orth
import Theorems.hex_ba.hex_5a.Thm_Formalism_L2_SG_Pf_nlam_orth_mapsTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : FlagG (VS D) D.R.rS T} (F0' : FlagG (VS D) D.R.rS T')
variable {F0'}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {Λ₀ : Submodule (𝓞 D.host.E) (VS D).V} {ν : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hν : ν ∈ NLam Λ₀ (lf D F0')) : ∀ y ∈ perpS (VS D) F0'.X, ν y ∈ perpS (VS D) F0'.X := by
  intro y hy
  rw [perp_iff_orth] at hy ⊢
  exact Formalism.L2.SG.Pf.nlam_orth_mapsTo hν y hy
end Formalism.L2.SG.Pf.FibreCounting
