-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phiB_algebraMap_maxUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:58:50.617658+00:00
-- url     : https://prove2.me/submissions/a5820b57-12b2-4dd0-8c6c-55261f120495

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Theorems.hex_0b.hex_ad.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_algebraMap_maxUnramified
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_algebraMap with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
variable {ε : PreTilt (normInteger K) p}
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_algebraMap (hε : PreTilt.untilt ε = 1) (x : BCrisPlus K p) :
    phiB hε (algebraMap (BCrisPlus K p) (BCris hε) x) =
      algebraMap (BCrisPlus K p) (BCris hε) (phiPlus K p x) :=
  IsLocalization.lift_eq _ x
end GroundTheory.PAdicHodge.ACris
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
local notation "K₀" => maxUnramified p K
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : PreTilt (normInteger ℂ_[p]) p}
    (hε : PreTilt.untilt ε = 1) (k : K₀) :
    phiB hε (algebraMap K₀ (BCris hε) k) = algebraMap K₀ (BCris hε) (maxUnramifiedFrobenius K k) :=
  calc phiB hε (algebraMap K₀ (BCris hε) k)
      = phiB hε (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap K₀ (BCrisPlus ℂ_[p] p) k)) :=
        congrArg _ (IsScalarTower.algebraMap_apply K₀ (BCrisPlus ℂ_[p] p) (BCris hε) k)
    _ = algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)
          (phiPlus ℂ_[p] p (algebraMap K₀ (BCrisPlus ℂ_[p] p) k)) :=
        phiB_algebraMap hε _
    _ = algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap K₀ (BCrisPlus ℂ_[p] p) (maxUnramifiedFrobenius K k)) :=
        congrArg _ (phiPlus_algebraMap_maxUnramified K k)
    _ = algebraMap K₀ (BCris hε) (maxUnramifiedFrobenius K k) :=
        (IsScalarTower.algebraMap_apply K₀ (BCrisPlus ℂ_[p] p) (BCris hε) (maxUnramifiedFrobenius K k)).symm
end GroundTheory.PAdicHodge.ACris
