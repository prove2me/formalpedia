-- Prove2me | solution 1 for Formalism.IndefR.FWT.exists_isExtVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:11:34.641714+00:00
-- url     : https://prove2.me/submissions/d76898f2-acf1-4628-8cdf-5fae9b5cc064

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.FWT
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (h : LowSm M) :
    ∃ v, IsExtVec M v := by
  choose w hw using fun τ => exists_ext (M.ds τ)
  exact ⟨fun τ => ⟨w τ, h τ (hw τ).2.1⟩, fun τ => ⟨(hw τ).1, (hw τ).2.1, (hw τ).2.2⟩⟩
end Formalism.IndefR.FWT
