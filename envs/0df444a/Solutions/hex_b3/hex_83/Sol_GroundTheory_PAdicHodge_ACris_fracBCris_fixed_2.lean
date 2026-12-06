-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.fracBCris_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:04:35.823513+00:00
-- url     : https://prove2.me/submissions/d619499a-ca63-421a-8308-49280a37924f

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_3c.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_mem_fracBCris
import Theorems.hex_b5.hex_b1.Thm_GroundTheory_PAdicHodge_bDeRham_fixed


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
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {x : 𝔹dR} (hx : x ∈ fracBCris hε hζ)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K), σ • x = x) :
    ∃ k ∈ maxUnramified p K, x = algClToBdRField p k := by
  obtain ⟨k, hk⟩ := bDeRham_fixed K x hfix
  have e : x = algClToBdRField p (k : PadicAlgCl p) := hk.symm
  refine ⟨k, ⟨k.2, ?_⟩, e⟩
  exact mem_unramifiedClosure_of_mem_fracBCris hε hζ (e ▸ hx)
end GroundTheory.PAdicHodge.ACris
