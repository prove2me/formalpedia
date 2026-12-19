-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_bCris_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:15:36.271158+00:00
-- url     : https://prove2.me/submissions/63c76c8a-ecb2-47eb-9c51-ce5928d8609b

import Mathlib
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Theorems.hex_00.hex_0b.Thm_GroundTheory_PAdicHodge_WAFrac_algebraMap_bCris_injective
import Theorems.hex_5b.hex_1d.Thm_GroundTheory_PAdicHodge_WAFrac_galB_injective
import Theorems.hex_3c.hex_3b.Thm_GroundTheory_PAdicHodge_WAFrac_exists_sub_eq_of_mul_eq
import Theorems.hex_fe.hex_1b.Thm_GroundTheory_PAdicHodge_WAFrac_algebraMap_padic_mul_periodTPlus
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 3200000
include hε hζ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {a b β : BCrisPlus ℂ_[p] p} (hb : b ≠ 0) {m : ℕ}
    (hβ : β * b = periodTPlus hε ^ m * a) (c : Gal(PadicAlgCl p/K) → ℚ_[p])
    (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
      algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (c σ) * periodTPlus hε * σ • b * b) :
    ∃ u : BCris hε, ∀ σ : Gal(PadicAlgCl p/K),
      galB hε σ u - u = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε := by
  have := isDomain_bCris hε hζ
  obtain ⟨u, hu⟩ := exists_sub_eq_of_mul_eq (S := BCris hε) (t := periodTPlus hε)
    (algebraMap_bCris_injective hε hζ) (fun σ : Gal(PadicAlgCl p/K) => galPlus σ) (fun σ => galB hε σ)
    (fun σ x => galB_algebraMap hε σ x) (fun σ => galB_injective hε σ) hb hβ
    (fun σ => algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (c σ) * periodTPlus hε) hrel
  exact ⟨u, fun σ => (hu σ).trans (algebraMap_padic_mul_periodTPlus hε (c σ))⟩
end GroundTheory.PAdicHodge.WAFrac
