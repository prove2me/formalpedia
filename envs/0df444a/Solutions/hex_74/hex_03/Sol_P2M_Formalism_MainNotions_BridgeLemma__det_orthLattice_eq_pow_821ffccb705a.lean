-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__det_orthLattice_eq_pow_821ffccb705a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:27.274568+00:00
-- url     : https://prove2.me/submissions/7e80c8ab-556c-496c-9520-db09fad1f8a0

import Definitions.hex_0a.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeStructureOfDet
import Definitions.hex_d0.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatDetSqOfCyclicDualQuotient
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_ef.hex_02.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MassLowerBoundOfMassFormula
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__dual_orthLattice_quotient_cyclic_baa7eb1c272d
import Theorems.hex_83.hex_93.Thm_P2M_Formalism_MainNotions_BridgeLemma__latDet_of_cyclic_dual_quotient_875394b8d154
import Theorems.hex_7d.hex_97.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isIntegral_of_unimodular_cabfd9cadd00
import Theorems.hex_82.hex_78.Thm_P2M_Formalism_MainNotions_BridgeLemma__orthLattice_isLattice_31b1e6cd27c5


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    ForPrimeFlagLattice D u fun F0 Λ => latDetH (D.sp.X 0).hT (L0X D Λ (lf D F0)) = ((Tu D u ^ D.R.f : ℕ) : ℝ) := by
  intro hTp h3 hsp F0 he hz Λ hrow
  obtain ⟨hΛ, hu, hlift, hconv⟩ := hrow.2.1
  obtain ⟨w₁, hw₁, hgen, hann⟩ := dual_orthLattice_quotient_cyclic F0 he hz Λ hΛ hu hlift.1 hconv.2 hTp.ne_zero
  refine latDet_of_cyclic_dual_quotient D _ (orthLattice_isLattice F0 he hz Λ hΛ hu) ?_ hTp hsp w₁ hw₁ hgen hann
  intro x hx
  exact (i_mem_dual _ _).2 fun y hy => orthLattice_isIntegral_of_unimodular Λ (lf D F0) hu y hy x hx
end Formalism.MainNotions.BridgeLemma₂
