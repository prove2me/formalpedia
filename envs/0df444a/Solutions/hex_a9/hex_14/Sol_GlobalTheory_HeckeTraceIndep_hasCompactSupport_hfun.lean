-- Prove2me | solution 1 for GlobalTheory.HeckeTraceIndep.hasCompactSupport_hfun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:26:57.439347+00:00
-- url     : https://prove2.me/submissions/a58c453d-cd82-4af6-8876-c773f288f228

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_78.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportHfun
import Theorems.hex_d8.hex_f8.Thm_GlobalTheory_HeckeTraceIndep_hfun_eq_zero
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeTraceIndep
variable {G : Type} [Group G]
variable (K' U : Subgroup G) [Fintype (K' ⧸ U.subgroupOf K')] (s : Finset G) (a : G → ℂ)
namespace GlobalTheory.HeckeTraceIndep
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] (hK'c : IsCompact (K' : Set G))
    (hK'o : IsOpen (K' : Set G)) : HasCompactSupport (hfun K' U s a) := by
  haveI : Finite (K' ⧸ U.subgroupOf K') := inferInstance
  refine HasCompactSupport.intro' (K := ⋃ q : K' ⧸ U.subgroupOf K', ⋃ g ∈ s,
    (Homeomorph.mulLeft (((q.out : K') : G) * g)⁻¹) ⁻¹' (K' : Set G)) ?_ ?_ ?_
  · exact isCompact_iUnion fun q => s.isCompact_biUnion fun g _ => (Homeomorph.isCompact_preimage _).2 hK'c
  · exact isClosed_iUnion_of_finite fun q => isClosed_biUnion_finset fun g _ =>
      (Subgroup.isClosed_of_isOpen _ hK'o).preimage (Homeomorph.continuous _)
  · intro y hy
    refine hfun_eq_zero K' U s a y fun q g hg hmem => hy ?_
    exact Set.mem_iUnion.2 ⟨q, Set.mem_iUnion₂.2 ⟨g, hg, hmem⟩⟩
end GlobalTheory.HeckeTraceIndep
