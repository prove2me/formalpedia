-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.over_of_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:43:13.814761+00:00
-- url     : https://prove2.me/submissions/8685a483-2817-4dd8-9d19-1053aefc9d82

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Theorems.hex_78.hex_9d.Thm_Formalism_MainNotions_N_K_plOf_idx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.BasicNotions.Loc
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution {w : ℕ} (hw : w ∈ K.rowsN i dc) : K.plOf i dc w ∈ placesOver D.host.E (D.nd.l i) := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  have hp : v ∈ K.plSet i dc := Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  rw [K.plOf_idx i dc hp]
  exact (dc.cover v).1 (Or.inl hv)
end Formalism.MainNotions.N.KBKa
