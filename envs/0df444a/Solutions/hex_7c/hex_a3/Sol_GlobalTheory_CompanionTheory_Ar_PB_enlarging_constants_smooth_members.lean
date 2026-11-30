-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.enlarging_constants_smooth_members
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:44.226481+00:00
-- url     : https://prove2.me/submissions/3b9878cb-9a2c-44c3-9ecd-95a55873d25e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
import Theorems.hex_16.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isPsh_of_isPosPot
import Theorems.hex_ac.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isSingWeight_mono
import Theorems.hex_3d.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isRegFamily_enlarge
import Theorems.hex_d3.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_smooth_member

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution :
    ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
      (Θ : LocPot X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X),
      IsPotential A L → IsSection A L s → IsSNC A L s m W → (∀ y, logNormSec L s y ≤ 0) →
      IsPotential A Θ → IsPosPot A Θ →
      (∀ th ph C₅ C₅', C₅ ≤ C₅' → IsSingWeight A L s th ph C₅ → IsSingWeight A L s th ph C₅') ∧
      (∀ th ph phT C t₀ C' t₀', |C| ≤ C' → 0 < t₀' → t₀' ≤ t₀ → t₀' ≤ Real.exp (-1) →
        IsRegFamily A Θ L s th ph phT C t₀ → IsPotential A th →
        IsRegFamily A Θ L s th ph phT C' t₀') ∧
      ∀ th u, IsPotential A th → A.Smooth u → IsPsh A (th + LocPot.ofFun u) →
        ∃ C₀, IsSingWeight A L s th u C₀ ∧
          IsRegFamily A Θ L s th u (fun _ => u) C₀ (Real.exp (-Real.exp 1)) ∧
            IsRegFamilyC2 A s u (fun _ => u) := by
  intro e X _ _ _ A Θ L s nb m W _ _ _ hs hΘ hΘpos
  have hΘp := AnMono.isPsh_of_isPosPot A Θ hΘpos
  refine ⟨fun th ph C₅ C₅' hC h => AnMono.isSingWeight_mono A L s hs th ph hC h,
    fun th ph phT C t₀ C' t₀' hC h0 h1 h2 hF hth => ?_,
    fun th u hth hu hp => AnMono.smooth_member A Θ L s hΘ hΘp hs th u hth hu hp⟩
  exact AnMono.isRegFamily_enlarge A Θ L s th ph phT hΘ hΘp hth hs hF hC h0 h1 h2
end GlobalTheory.CompanionTheory.Ar.PB
