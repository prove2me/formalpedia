-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_bCrisPlus_fixed_eq_of_iterate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:42:49.872484+00:00
-- url     : https://prove2.me/submissions/1145ed69-0207-422e-98af-4bf874ec4418

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Theorems.hex_e3.hex_40.Thm_GroundTheory_PAdicHodge_ACris_aeval_minpoly_eq_zero_of_iterate
import Theorems.hex_d8.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_bCrisPlus_bCris_injective
import Theorems.hex_ba.hex_27.Thm_GroundTheory_PAdicHodge_ACris_bCris_fixed
import Theorems.hex_0e.hex_a2.Thm_GroundTheory_PAdicHodge_ACris_exists_bCrisPlus_fixed_eq_of_mem_maxUnramified
import Theorems.hex_04.hex_10.Thm_GroundTheory_PAdicHodge_ACris_galB_iterate_phiB
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_aa.hex_e1.Thm_GroundTheory_PAdicHodge_ACris_iotaB_periodTCris
import Theorems.hex_45.hex_5d.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_iotaPlus_eq
import Theorems.hex_14.hex_75.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_minpoly_eq
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_fd.hex_52.Thm_GroundTheory_PAdicHodge_eq_pow_mul_of_map_eq
import Theorems.hex_e4.hex_9e.Thm_GroundTheory_PAdicHodge_iterate_pow_mul_eq_of_map_eq
import Theorems.hex_78.hex_30.Thm_GroundTheory_PAdicHodge_map_pow_mul_pow_mul
import Theorems.hex_91.hex_47.Thm_GroundTheory_PAdicHodge_mem_maxUnramified
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000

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
open _root_.WittVector Polynomial
namespace ACris
section Generic
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
theorem iterate_phiB_algebraMap (n : ℕ) (y : BCrisPlus F p) :
    (phiB hε)^[n] (algebraMap (BCrisPlus F p) (BCris hε) y) =
      algebraMap (BCrisPlus F p) (BCris hε) ((phiPlus F p)^[n] y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, phiB_algebraMap]
end Generic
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
section Generic
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
theorem phiB_periodTCris : phiB hε (periodTCris hε) = (p : BCris hε) * periodTCris hε :=
  ((phiB_algebraMap hε _).trans
    (congrArg _ ((phiPlus_algebraMap _).trans (congrArg _ (phi_periodT_eq_mul hε))))).trans
    (by simp only [map_mul, map_natCast])
end Generic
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
section Generic
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
theorem algebraMap_iterate_phiPlus_eq {x : BCris hε} {m : ℕ} {y : BCrisPlus F p}
    (hy : algebraMap (BCrisPlus F p) (BCris hε) y = periodTCris hε ^ m * x) (n : ℕ) :
    algebraMap (BCrisPlus F p) (BCris hε) ((phiPlus F p)^[n] y) =
      ((p : BCris hε) ^ n * periodTCris hε) ^ m * (phiB hε)^[n] x :=
  (iterate_phiB_algebraMap hε n y).symm.trans ((congrArg (phiB hε)^[n] hy).trans
    (iterate_pow_mul_eq_of_map_eq (phiB hε) (map_natCast _ p) (phiB_periodTCris hε) x m n))
end Generic
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
section Algebra
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
end Algebra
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
include hζ
set_option maxHeartbeats 1600000
theorem solution {x : BCris hε}
    (hx : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ x = x) {m : ℕ} {y x₁ : BCrisPlus ℂ_[p] p}
    (hy : algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) y = periodTCris hε ^ m * x)
    (hx₁ : algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) x₁ = (phiB hε)^[m] x) :
    ∃ y' : BCrisPlus ℂ_[p] p, (∀ σ : Gal(PadicAlgCl p/K), σ • y' = y') ∧
      algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) y' = x := by
  obtain ⟨k, hk⟩ := bCris_fixed hε hζ x hx
  obtain ⟨k₁, hk₁⟩ := bCris_fixed hε hζ ((phiB hε)^[m] x) fun σ => galB_iterate_phiB hε σ (hx σ) m
  have hk' := hk.trans (algebraMap_intermediateField_bDeRham K k)
  have hk₁' := hk₁.trans (algebraMap_intermediateField_bDeRham K k₁)
  have hιy : iotaPlus ℂ_[p] p y = iota ℂ_[p] p (periodT hε) ^ m * algClToBdR p k :=
    eq_pow_mul_of_map_eq (iotaB hε hζ) (algebraMap 𝔹 𝔹dR) (IsFractionRing.injective 𝔹 𝔹dR)
      ((iotaB_algebraMap hε hζ y).symm.trans (congrArg _ hy)) (iotaB_periodTCris hε hζ) hk'
  have hιx₁ : iotaPlus ℂ_[p] p x₁ = algClToBdR p k₁ :=
    IsFractionRing.injective 𝔹 𝔹dR
      ((iotaB_algebraMap hε hζ x₁).symm.trans ((congrArg _ hx₁).trans hk₁'))
  have hφy : (phiPlus ℂ_[p] p)^[m] y = ((p : BCrisPlus ℂ_[p] p) ^ m *
      algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε)) ^ m * x₁ :=
    algebraMap_bCrisPlus_bCris_injective hε hζ ((algebraMap_iterate_phiPlus_eq hε hy m).trans
      ((congrArg (fun z => ((p : BCris hε) ^ m * periodTCris hε) ^ m * z) hx₁.symm).trans
        (map_pow_mul_pow_mul (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)) (map_natCast _ p) m m
          (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε)) x₁).symm))
  have hroot := aeval_minpoly_eq_zero_of_iterate hε hζ hιy hιx₁ hφy
  have hint : IsIntegral ℚ_[p] (k : PadicAlgCl p) := Algebra.IsIntegral.isIntegral _
  have hmin : minpoly ℚ_[p] (k : PadicAlgCl p) = minpoly ℚ_[p] (k₁ : PadicAlgCl p) :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hroot (minpoly.monic hint)
  have hk0 : (k : PadicAlgCl p) ∈ maxUnramified p K :=
    mem_maxUnramified.2 ⟨k.2, mem_unramifiedClosure_of_minpoly_eq hmin
      (mem_unramifiedClosure_of_iotaPlus_eq hιx₁)⟩
  exact exists_bCrisPlus_fixed_eq_of_mem_maxUnramified hε hζ hk0 hk'
