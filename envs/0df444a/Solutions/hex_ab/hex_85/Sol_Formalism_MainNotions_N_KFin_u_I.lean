-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.u_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:45:45.578301+00:00
-- url     : https://prove2.me/submissions/2a1d2591-2d20-4717-8f0d-eb125192effd

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Theorems.hex_af.hex_63.Thm_Formalism_MainNotions_N_KFin_u_mem
import Theorems.hex_69.hex_23.Thm_Formalism_MainNotions_N_KFin_uCol_spec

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
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.RepresentationBoundsCohomology.FIN ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (δO : D.nd.O i)
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (l : K.Col i dc) (hU : UnrHom i dc l) : ∀ g ∈ Icol i dc l, u i dc l (g : D.nd.Om ≃ₐ[D.host.E] D.nd.Om) = 0 := by
  intro g hg
  rw [u_mem]
  obtain ⟨⟨_, hI, _⟩, _⟩ := uCol_spec i dc l hU
  exact hI g hg
end Formalism.MainNotions.N.KFin
