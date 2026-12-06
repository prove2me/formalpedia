-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_fixed_iotaB_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:54:37.243248+00:00
-- url     : https://prove2.me/submissions/29c311c2-ad4b-475e-9de8-06a6f5706634

import Mathlib
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Theorems.hex_31.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_exists_bCrisPlus_fixed
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_3c.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_mem_fracBCris
import Theorems.hex_b5.hex_b1.Thm_GroundTheory_PAdicHodge_bDeRham_fixed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 3200000

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
omit [FiniteDimensional ℚ_[p] K]
theorem exists_bCris_fixed {k : PadicAlgCl p} (hk : k ∈ maxUnramified p K) :
    ∃ x : BCris hε, (∀ σ : Gal(PadicAlgCl p/K), galB hε σ x = x) ∧
      iotaB hε hζ x = algebraMap 𝔹 𝔹dR (algClToBdR p k) := by
  obtain ⟨x, hx, hxk⟩ := exists_bCrisPlus_fixed hk
  refine ⟨algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) x, fun σ => ?_, ?_⟩
  · rw [galB_algebraMap]
    exact congrArg (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)) (hx σ)
  · rw [iotaB_algebraMap, hxk]
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
theorem fracBCris_fixed [FiniteDimensional ℚ_[p] K] {x : 𝔹dR} (hx : x ∈ fracBCris hε hζ)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K), σ • x = x) :
    ∃ k ∈ maxUnramified p K, x = algClToBdRField p k := by
  obtain ⟨k, hk⟩ := bDeRham_fixed K x hfix
  have e : x = algClToBdRField p (k : PadicAlgCl p) := hk.symm
  refine ⟨k, ⟨k.2, ?_⟩, e⟩
  exact mem_unramifiedClosure_of_mem_fracBCris hε hζ (e ▸ hx)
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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000
theorem solution [FiniteDimensional ℚ_[p] K] {x : 𝔹dR} (hx : x ∈ fracBCris hε hζ)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K), σ • x = x) :
    ∃ y : BCris hε, (∀ σ : Gal(PadicAlgCl p/K), galB hε σ y = y) ∧ iotaB hε hζ y = x := by
  obtain ⟨k, hk, hxk⟩ := fracBCris_fixed (K := K) hε hζ hx hfix
  obtain ⟨y, hy, hyk⟩ := exists_bCris_fixed (K := K) hε hζ hk
  exact ⟨y, hy, by rw [hyk, hxk]; rfl⟩
