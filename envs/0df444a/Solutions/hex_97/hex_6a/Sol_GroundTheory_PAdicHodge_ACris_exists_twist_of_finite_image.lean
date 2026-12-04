-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_twist_of_finite_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:39:54.596342+00:00
-- url     : https://prove2.me/submissions/7ef61546-3d21-4c68-a283-009e386e8654

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_65.hex_40.Thm_GroundTheory_PAdicHodge_EigenChar_eq_of_mul_eq
import Theorems.hex_4e.hex_e4.Thm_GroundTheory_PAdicHodge_EigenChar_exists_eigenChar
import Theorems.hex_51.hex_39.Thm_GroundTheory_PAdicHodge_EigenChar_exists_fixingSubgroup_of_finite_image
import Theorems.hex_aa.hex_84.Thm_GroundTheory_PAdicHodge_EigenChar_exists_twist_of_unramified
import Theorems.hex_a9.hex_40.Thm_GroundTheory_PAdicHodge_EigenChar_galRes_apply
import Theorems.hex_08.hex_36.Thm_GroundTheory_PAdicHodge_EigenChar_mem_inertia_of_degree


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
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : ℂ_[p]} (hx0 : x ≠ 0) (ψ : Gal(PadicAlgCl p/K) →* ℚ_[p]ˣ)
    (hψc : Continuous ψ) (hψx : ∀ σ, σ • x = algebraMap ℚ_[p] ℂ_[p] (ψ σ) * x)
    (hfin : (ψ '' {σ | ∀ u ∈ unramifiedClosure p, σ u = u}).Finite) :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), ∃ hKL : K ≤ L, FiniteDimensional ℚ_[p] L ∧
      ∃ (f : ℕ) (c : (AInf ℂ_[p] p)ˣ), 0 < f ∧
        ∀ σ : Gal(PadicAlgCl p/L), ∃ z : ℤ_[p],
          (z : ℚ_[p]) = ((ψ (galRes hKL σ) : ℚ_[p]ˣ) : ℚ_[p]) ^ f ∧
          σ • (c : AInf ℂ_[p] p) = IsPerfectoidField.padicIntToWitt p z * (c : AInf ℂ_[p] p) := by
  obtain ⟨E, hE, hEψ⟩ := exists_fixingSubgroup_of_finite_image ψ hψc _ hfin
  have : IsScalarTower ℚ_[p] K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE' : FiniteDimensional ℚ_[p] E := Module.Finite.trans K E
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), L = E.restrictScalars ℚ_[p] :=
    ⟨_, rfl⟩
  have hLE : ∀ y, y ∈ L ↔ y ∈ E := fun y => by rw [hL]; exact IntermediateField.mem_restrictScalars _
  have hKL : K ≤ L := fun k hk => (hLE _).2 (E.algebraMap_mem ⟨k, hk⟩)
  have : FiniteDimensional ℚ_[p] L := by subst hL; exact hE'
  have hres : ∀ σ : Gal(PadicAlgCl p/L), galRes hKL σ ∈ E.fixingSubgroup := fun σ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun e he => σ.commutes ⟨e, (hLE e).2 he⟩
  obtain ⟨ψL, -, hψLx⟩ := exists_eigenChar (K := L) hx0 (fun σ => ⟨_, hψx (galRes hKL σ)⟩)
  have hψL : ∀ σ, ψL σ = ψ (galRes hKL σ) := fun σ =>
    Units.ext (eq_of_mul_eq hx0 ((hψLx σ).symm.trans (hψx (galRes hKL σ))))
  obtain ⟨f, hf, c, hc⟩ := exists_twist_of_unramified hx0 ψL hψLx (fun σ hσ => by
    have h3 := mem_inertia_of_degree hσ
    rw [hψL]
    refine hEψ _ (hres σ) fun u hu => ?_
    rw [galRes_apply]
    exact h3 u hu)
  refine ⟨L, hKL, this, f, c, hf, fun σ => ?_⟩
  obtain ⟨z, hz, hzc⟩ := hc σ
  exact ⟨z, by rw [hz, hψL], hzc⟩
end GroundTheory.PAdicHodge.ACris
