-- Prove2me | solution 1 for GlobalTheory.Core.Cls.TrueF.selBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:59:40.488739+00:00
-- url     : https://prove2.me/submissions/19922c40-6281-4e0e-b792-bdc5f8884936

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TrueColumnTupleTrivialEqOne
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Theorems.hex_a5.hex_cf.Thm_GlobalTheory_Core_Cls_IsTrue_selB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Cls
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Core.Cls
namespace TrueF
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : TrueF Fm) : SelBF Fm := ⟨0, fun x _ hx i => (h x hx i).selB⟩
end TrueF
end GlobalTheory.Core.Cls
