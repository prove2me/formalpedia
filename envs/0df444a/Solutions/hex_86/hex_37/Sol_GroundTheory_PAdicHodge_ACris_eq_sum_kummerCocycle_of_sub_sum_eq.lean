-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.eq_sum_kummerCocycle_of_sub_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:53:59.351048+00:00
-- url     : https://prove2.me/submissions/3ccc5cfb-9fc5-4cef-a2ba-648432447f5c

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_a0.hex_04.Thm_GroundTheory_PAdicHodge_ACris_eq_sum_of_sub_sum_eq
import Theorems.hex_f8.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap_padic
import Theorems.hex_c9.hex_38.Thm_GroundTheory_PAdicHodge_ACris_galB_logTeichB
import Theorems.hex_78.hex_9b.Thm_GroundTheory_PAdicHodge_ACris_galB_periodTCris
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

/- Private copy of GroundTheory.PAdicHodge.ACris.isUnit_periodTCris with its own proof. -/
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
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.isUnit_periodTCris : IsUnit (periodTCris hε) :=
  IsLocalization.Away.algebraMap_isUnit _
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 8000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) (c : Gal(PadicAlgCl p/K) → ℚ_[p])
    {y : BCris hε}
    (hy : ∀ σ, galB hε σ y - y = algebraMap ℚ_[p] (BCris hε) (c σ) * periodTCris hε)
    {n : ℕ} (f : Fin n → ℚ_[p]) (x : Fin n → 𝒪♭) (hx0 : ∀ i, x i ≠ 0)
    (hfix : ∀ i, ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]) = ((PreTilt.untilt (x i) : 𝒪) : ℂ_[p]))
    (hx : ∀ i, PreTilt.untilt (x i) - 1 ∈ Ideal.span {(p : 𝒪)}) (l : ℚ_[p])
    (hl : y - ∑ i, algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i) =
      algebraMap ℚ_[p] (BCris hε) l * periodTCris hε) (σ : Gal(PadicAlgCl p/K)) :
    c σ = ∑ i, f i * (kummerCocycle hε hζ (hx0 i) (hfix i) σ : ℚ_[p]) +
      l * (((cycloChar K σ : ℤ_[p]) : ℚ_[p]) - 1) := by
  have : IsDomain (BCris hε) := isDomain_bCris hε hζ
  exact eq_sum_of_sub_sum_eq (algebraMap ℚ_[p] (BCris hε)) (algebraMap ℚ_[p] (BCris hε)).injective
    (galB hε σ) (galB_algebraMap_padic hε σ) (isUnit_periodTCris hε) (galB_periodTCris hε hζ σ) (hy σ)
    f (fun i => (kummerCocycle hε hζ (hx0 i) (hfix i) σ : ℚ_[p])) (fun i => logTeichB hε (hx i))
    (fun i => galB_logTeichB hε hζ (hx0 i) (hfix i) (hx i) σ) hl
end GroundTheory.PAdicHodge.ACris
