-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:19:56.904076+00:00
-- url     : https://prove2.me/submissions/4dc697c8-4ba2-4b81-ac33-c9b4c8866b5b

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
import Theorems.hex_28.hex_93.Thm_GroundTheory_PAdicHodge_AInf_isAdicComplete_p
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge
namespace ACris
section Defs
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
variable {ε : PreTilt (normInteger K) p}
theorem phiB_algebraMap (hε : PreTilt.untilt ε = 1) (x : BCrisPlus K p) :
    phiB hε (algebraMap (BCrisPlus K p) (BCris hε) x) =
      algebraMap (BCrisPlus K p) (BCris hε) (phiPlus K p x) :=
  IsLocalization.lift_eq _ x
end Defs
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Padic
end Padic
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge
namespace ACris
section Defs
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
end Defs
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Padic
end Padic
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
theorem phiB_algebraMap_padic (q : ℚ_[p]) :
    phiB hε (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q)) =
      algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q) :=
  (phiB_algebraMap hε _).trans (congrArg _ (phiPlus_algebraMap_padic q))
end ACris
end GroundTheory.PAdicHodge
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
theorem solution (q : ℚ_[p]) :
    phiB hε (algebraMap ℚ_[p] (BCris hε) q) = algebraMap ℚ_[p] (BCris hε) q := by
  exact phiB_algebraMap_padic hε q
