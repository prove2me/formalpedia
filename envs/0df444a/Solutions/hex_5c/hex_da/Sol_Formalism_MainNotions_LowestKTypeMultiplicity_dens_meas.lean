-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.dens_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:41:22.387133+00:00
-- url     : https://prove2.me/submissions/a8857248-2b28-4e00-87f1-9d541edf6023

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_3a.hex_6d.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_rp_repOfHC
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_1f.hex_c1.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_hsNormSq
import Theorems.hex_c4.hex_63.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_measurable_bcWeight
import Theorems.hex_d4.hex_d2.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_ae_mem_generic_quadruples
import Theorems.hex_d3.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isOpen_Om
import Theorems.hex_4e.hex_b8.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Ibc_int_meas
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4f.hex_9c.Thm_Formalism_MainNotions_BesselShellMomentBounds_bcWeight_off


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
open Classical
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (L : LocBessel k r) (hk : 2 ≤ k) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hsec : IsSection k r L.z L.z' μsec) (f : Mx k r → (L.Wq →L[ℂ] L.Wp)) (hF : ContinuousOn f (UH (Hpk k r))) :
    Measurable (Formalism.MainNotions.BesselShellMomentBounds.dens L f μsec) := by
  have : SigmaFinite L.μW := L.hμW.1.1
  have : SigmaFinite L.μW' := L.hμW'.1.1
  have : SFinite L.μN := by unfold LocBessel.μN; infer_instance
  obtain ⟨_, _, hπ⟩ := rp_repOfHC k r L.z L.u L.Wp L.π L.hz.1 L.hz.2 L.hπ
  obtain ⟨_, _, hπ'⟩ := rp_repOfHC k r L.z' L.u' L.Wq L.π' L.hz'.1 L.hz'.2 L.hπ'
  have hint := Ibc_int_meas L.z L.z' L.c μsec hsec hπ hπ' hF ((L.μW.prod L.μN).prod (L.μW'.prod L.μN))
  have heq : ∀ p ∈ Om (k := k) (r := r) L.z L.z', L.J f (bigCell k r p.1 (μsec p.2)) =
      ∫ q, (Om L.z L.z' ×ˢ S4 L.z L.z').piecewise (Ibc L.z L.z' L.c L.π L.π' f μsec) 0 (p, q)
        ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN)) := by
    intro p hp
    have e1 : L.J f (bigCell k r p.1 (μsec p.2)) = ∫ q, Ibc L.z L.z' L.c L.π L.π' f μsec (p, q)
        ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN)) := rfl
    rw [e1]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_generic_quadruples L] with q hq
    rw [Set.piecewise_eq_of_mem _ _ _ (show (p, q) ∈ Om (k := k) (r := r) L.z L.z' ×ˢ S4 (k := k) (r := r) L.z L.z' from
      ⟨hp, hq⟩)]
  have hfin : Formalism.MainNotions.BesselShellMomentBounds.dens L f μsec = (Om (k := k) (r := r) L.z L.z').indicator
      (fun p => bcWeight k r (Tz k r L.z) (Tz k r L.z') p *
        hsNormSq (∫ q, (Om L.z L.z' ×ˢ S4 L.z L.z').piecewise (Ibc L.z L.z' L.c L.π L.π' f μsec) 0 (p, q)
          ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN)))) := by
    funext p
    by_cases hp : p ∈ Om (k := k) (r := r) L.z L.z'
    · rw [Set.indicator_of_mem hp, ← heq p hp]
      rfl
    · rw [Set.indicator_of_notMem hp]
      unfold Formalism.MainNotions.BesselShellMomentBounds.dens
      rw [Formalism.MainNotions.BesselShellMomentBounds.bcWeight_off hk _ _ p hp, zero_mul]
  rw [hfin]
  refine Measurable.indicator ?_ (isOpen_Om L.z L.z').measurableSet
  exact (measurable_bcWeight _ _).mul (continuous_hsNormSq.comp_stronglyMeasurable hint).measurable
end Formalism.MainNotions.LowestKTypeMultiplicity
