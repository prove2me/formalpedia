-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.clsCrd_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:15.720944+00:00
-- url     : https://prove2.me/submissions/e9203287-512a-4fc3-b942-e5ff06f9047d

import Definitions.hex_a8.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DualLStable
import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_4d.hex_a0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_PrVTensInt
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (u : D.what₂.Word) (c : (D.mem u).C.cls D.R.m) :
    Module.Finite (𝓞 D.host.E) (clsCrd D u D.R.m le_rfl c) := by
  letI := D.host.cmStar
  rw [Module.Finite.iff_fg]
  exact (D.clsLat_lat u D.R.m c).fg.map _
end Formalism.L2.GlobalTheoryTheory.Br
