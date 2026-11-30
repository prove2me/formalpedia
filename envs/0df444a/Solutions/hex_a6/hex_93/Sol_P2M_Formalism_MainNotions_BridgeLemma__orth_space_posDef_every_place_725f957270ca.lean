-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__orth_space_posDef_every_place_725f957270ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:29:08.602349+00:00
-- url     : https://prove2.me/submissions/530d662c-2b8d-47c5-8ef7-8b0f324f8fa1

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Theorems.hex_8b.hex_17.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_isometry_65fb965aa1de
import Theorems.hex_b0.hex_8b.Thm_P2M_Formalism_MainNotions_BridgeLemma__orth_embedding_mem_orth_plus_1c2486f1ccfd
import Theorems.hex_37.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__eq_zero_of_embedding_mem_isotropic_0ba084809da3
import Theorems.hex_9b.hex_c7.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_posX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include he hz
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hT : 0 < Tu D u) : Cnt.IsPosDef (D.sp.X 0).hT := by
  intro τ x hx
  have h1 := p_posX D (Tu D u) hT (lf D F0) τ (D.sp.iXY 0 x) (orth_embedding_mem_orth_plus F0 he hz x)
    (fun h => hx (eq_zero_of_embedding_mem_isotropic F0 he h))
  unfold nrm at h1
  rwa [orth_embedding_isometry] at h1
end Formalism.MainNotions.BridgeLemma₂
