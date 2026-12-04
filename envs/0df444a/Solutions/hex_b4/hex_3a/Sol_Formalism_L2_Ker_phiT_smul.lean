-- Prove2me | solution 1 for Formalism.L2.Ker.phiT_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:42.523997+00:00
-- url     : https://prove2.me/submissions/41cf3a27-f7e6-4d02-a581-7f1672640e41

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (K : Type) [Field K] {a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
    (d : DecoSet E a ST SG) (d' : DecoSet E b ST SG') (γ : UF E a) (h : GLG E a SG) (γ' : UF E b) (h' : GLG E b SG')
    (x : HomE E a b) :
    phiT K ((γ, h) • d).1 ((γ', h') • d').1 (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = phiT K d.1 d'.1 x := by
  have hat : ∀ (P : ST) y, y ∈ ((γ, h) • d).1.at P.1 ↔ γ.1.symm y ∈ d.1.at P.1 := fun P y => mem_localization_gmap _ _ _ _
  have hat' : ∀ (P : ST) y, y ∈ ((γ', h') • d').1.at P.1 ↔ γ'.1.symm y ∈ d'.1.at P.1 := fun P y => mem_localization_gmap _ _ _ _
  have hf : ∀ (P : ST) y, ((γ, h) • d).1.f P y = d.1.f P (γ.1.symm y) := fun _ _ => rfl
  have hf' : ∀ (P : ST) y, ((γ', h') • d').1.f P y = d'.1.f P (γ'.1.symm y) := fun _ _ => rfl
  have hx : ∀ y, (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) y = γ'.1 (x (γ.1.symm y)) := fun _ => rfl
  have key : (∀ P : ST, ∀ y ∈ ((γ, h) • d).1.at P.1,
      (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) y ∈ ((γ', h') • d').1.at P.1 ∧
        ((γ', h') • d').1.f P ((γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) y) = ((γ, h) • d).1.f P y) ↔
      (∀ P : ST, ∀ y ∈ d.1.at P.1, x y ∈ d'.1.at P.1 ∧ d'.1.f P (x y) = d.1.f P y) := by
    constructor
    · intro H P y hy
      have := H P (γ.1 y) ((hat P _).2 (by rwa [LinearEquiv.symm_apply_apply]))
      rw [hx, hat', hf', hf, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
      exact this
    · intro H P y hy
      rw [hx, hat', hf', hf, LinearEquiv.symm_apply_apply]
      exact H P _ ((hat P y).1 hy)
  unfold phiT
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.1 h1) h2
  · exact absurd (key.2 h2) h1
  · rfl
end Formalism.L2.Ker
