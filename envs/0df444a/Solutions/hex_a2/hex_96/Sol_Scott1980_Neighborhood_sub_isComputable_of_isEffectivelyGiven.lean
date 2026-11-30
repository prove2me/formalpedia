-- Prove2me | solution 1 for Scott1980.Neighborhood.sub_isComputable_of_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:36.404416+00:00
-- url     : https://prove2.me/submissions/3898798b-431d-44ab-bbb4-5d4e56639fcb

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
import Theorems.hex_28.hex_8e.Thm_Scott1980_Neighborhood_subApprox_isComputable
import Theorems.hex_4c.hex_91.Thm_Scott1980_Neighborhood_ComputablePresentation_eq_computable
import Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_a6.hex_23.Thm_Scott1980_Neighborhood_funConsChar_spec
import Theorems.hex_e2.hex_ea.Thm_Scott1980_Neighborhood_primrec_funConsChar


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (h : E.IsEffectivelyGiven) :
    ∃ Pfun : ComputablePresentation (funSpace E E),
      IsComputableMap Pfun Pfun (subApprox (E := E)) := by
  obtain ⟨P⟩ := h
  obtain ⟨incl, hinclp, hincls⟩ := P.incl_computable
  obtain ⟨eq, heqp, heqs⟩ := P.eq_computable
  obtain ⟨fc, hfcp, hfcs⟩ := P.cons_computable
  have hincl' : ∀ s, incl s = 1 ↔ P.X s.unpair.1 ⊆ P.X s.unpair.2 := fun s => (hincls s).symm
  have heq' : ∀ s, eq s = 1 ↔ P.X s.unpair.1 = P.X s.unpair.2 := fun s => (heqs s).symm
  have hgN : ∀ c, funConsChar P P fc fc c = 1 ↔
      (stepFun (funListOf P P (decodeList c)) : Set (ApproximableMap E E)).Nonempty :=
    fun c => funConsChar_spec P P fc fc (fun s => (hfcs s).symm) (fun s => (hfcs s).symm) c
  refine ⟨funPresentation P P (funConsChar P P fc fc) incl incl eq hgN
    (primrec_funConsChar P P fc fc hfcp hfcp) hincl' hinclp hincl' hinclp heq' heqp,
    subApprox_isComputable P (funConsChar P P fc fc) hgN incl eq
      (primrec_funConsChar P P fc fc hfcp hfcp) hincl' hinclp heq' heqp⟩
end Scott1980.Neighborhood
