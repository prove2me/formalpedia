-- Prove2me | solution 1 for GlobalTheory.bridge_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:12:21.898735+00:00
-- url     : https://prove2.me/submissions/af3ba455-a97d-495d-8fc0-83ba4b22b1af

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Theorems.hex_71.hex_c0.Thm_GlobalTheory_finrank_le_of_subset_closure_range
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.HubLoc Module
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    finrank ℚ_[D.nd.l i] ↥(D.nbr i w hw).Kw.1 ≤ 4 * D.R.n := by
  have h1 : finrank ℚ D.host.E = 4 * D.R.ord := D.host.finrank_cmField
  have h2 := finrank_le_of_subset_closure_range
    ((D.nbr i w hw).j.comp (algebraMap D.host.E D.nd.Om)) (D.nbr i w hw).Kw.1 (D.nbr i w hw).j_dense
  have h3 : D.R.n = D.R.ord := rfl
  have h4 : finrank ℚ D.host.E = 4 * D.R.n := by rw [h1, h3]
  exact le_trans h2 h4.le
end GlobalTheory
