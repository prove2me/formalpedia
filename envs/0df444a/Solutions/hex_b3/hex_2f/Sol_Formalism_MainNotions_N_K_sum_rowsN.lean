-- Prove2me | solution 1 for Formalism.MainNotions.N.K.sum_rowsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:43:05.075674+00:00
-- url     : https://prove2.me/submissions/18cd7377-6f52-474e-b4a1-aa78a9c1eb6b

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_f8.hex_69.Thm_Formalism_MainNotions_N_K_row_mem_plSet
import Theorems.hex_a0.hex_f4.Thm_Formalism_MainNotions_N_K_idx_inj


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.K
theorem _root_.solution {β : Type} [AddCommMonoid β] (f : ℕ → β) :
    ∑ n ∈ rowsN i dc, f n = ∑ v ∈ dc.row, f (idx i dc v) := by
  unfold rowsN
  exact Finset.sum_image (by
    intro x hx y hy hxy
    exact idx_inj i dc (row_mem_plSet i dc hx) (row_mem_plSet i dc hy) hxy)
end Formalism.MainNotions.N.K
