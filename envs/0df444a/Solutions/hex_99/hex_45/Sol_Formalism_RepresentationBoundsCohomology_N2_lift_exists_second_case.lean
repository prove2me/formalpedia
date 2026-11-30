-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.lift_exists_second_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:05:04.282435+00:00
-- url     : https://prove2.me/submissions/874aa5ef-194f-42c0-aebc-a9d2f87a84ae

import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
import Definitions.hex_32.hex_23.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_PhiOnto
import Definitions.hex_4b.hex_28.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_LiftExistsSecondCase
import Theorems.hex_00.hex_2d.Thm_Formalism_RepresentationBoundsCohomology_N2_homKillsB
import Theorems.hex_96.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_N2_aeval_mem
import Theorems.hex_2b.hex_22.Thm_Formalism_RepresentationBoundsCohomology_N2_zero_notMem_JSet
import Theorems.hex_f0.hex_c9.Thm_Formalism_RepresentationBoundsCohomology_N2_prod_eig_dvd
import Theorems.hex_e4.hex_89.Thm_Formalism_CoboundaryTransfers_finiteClassesLift_holds
import Theorems.hex_c2.hex_21.Thm_Formalism_CoboundaryTransfers_wachLatticeUnramified_statement
import Theorems.hex_3b.hex_ec.Thm_Formalism_LIFT_GradedDegree_aeval_mem
import Theorems.hex_77.hex_82.Thm_Formalism_RepresentationBoundsCohomology_N2_extension_class_is_cocycle
import Theorems.hex_fe.hex_2d.Thm_Formalism_RepresentationBoundsCohomology_N2_phi_map_surjective
import Theorems.hex_90.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_N2_rational_points_map_surjective
import Theorems.hex_55.hex_6d.Thm_Formalism_RepresentationBoundsCohomology_N2_regulator_bound_for_l
import Theorems.hex_c5.hex_97.Thm_Formalism_RepresentationBoundsCohomology_N2_regulator_bound_for_x


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial Formalism.CoboundaryTransfers
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatLiftB := by
  intro ℓ _ A _ _ B M u s H jumps hp hφX hγX hγQ hs h2 hv D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ S
    H₁ H₂ _ _ _ _ cl₁ cl₂ Hf₁ Hf₂ g I _ hQI hφI hRX hRL hNT hXK hSemi hNat hC1 hC2 hInj hE1 hE2 hRO
  set eW := eWB ℓ H s with heW

  have hCK : CokerKilled S eW := by
    intro n hn
    rw [hp]
    exact homKillsB S.π u hγX s H hs h2 hv hXK n hn

  have hInt₁ : ∀ κ ∈ Hf₁, ∃ pr : W₁.Z1, W₁.Cocycle (pr : D₁ × D₁).1 (pr : D₁ × D₁).2 ∧
      cl₁ pr = ((ℓ : ℤ_[ℓ]) ^ eW) • κ := by
    intro κ hκ
    obtain ⟨E, hEK, hED⟩ := hE1 κ hκ
    exact extension_class_is_cocycle ℓ A B M D₁ W₁ H₁ cl₁ κ E eW hED (homKillsB E.S.π u hγX s H hs h2 hv hEK)
  have hInt₂ : ∀ κ ∈ Hf₂, ∃ pr : W₂.Z1, W₂.Cocycle (pr : D₂ × D₂).1 (pr : D₂ × D₂).2 ∧
      cl₂ pr = ((ℓ : ℤ_[ℓ]) ^ eW) • κ := by
    intro κ hκ
    obtain ⟨E, hEK, hED⟩ := hE2 κ hκ
    exact extension_class_is_cocycle ℓ A B M D₂ W₂ H₂ cl₂ κ E eW hED (homKillsB E.S.π u hγX s H hs h2 hv hEK)

  have hRS : RatSurj S :=
    rational_points_map_surjective ℓ A B M D₀ D₁ D₂ W₀ W₁ W₂ S H₁ H₂ cl₁ cl₂ Hf₁ Hf₂ g eW hp hNat hC2 hInj hRO hInt₁

  have h1 := phi_map_surjective ℤ_[ℓ] A B M D₀ W₀ I 1 (M + 1) ⟨1, by rw [hφX]; ring⟩ (by omega) hQI hφI

  have hstab : ∀ n ∈ W₀.N.restrictScalars ℤ_[ℓ], W₀.γ n ∈ W₀.N.restrictScalars ℤ_[ℓ] := by
    intro n hn
    obtain ⟨x', hx', h⟩ := W₀.γ_N n hn
    have : W₀.γ n = n + B.X • x' := by rw [← h]; abel
    rw [this]
    exact W₀.N.add_mem hn (W₀.N.smul_mem _ hx')
  have h3 : ∀ y, W₀.QInv y → aeval W₀.γ ((X - 1) *
      ∏ j ∈ JSet jumps M, (X - C (((u ^ (-j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])))) y ∈ W₀.N := by
    intro y hy
    obtain ⟨R, hR⟩ := prod_eig_dvd jumps M (fun j => (X - C (((u ^ (-j) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))))
    have e0 : (X - C (((u ^ (-(0 : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) : ℤ_[ℓ][X]) = X - 1 := by simp
    simp only [e0] at hR
    rw [hR, mul_comm, map_mul, Module.End.mul_apply]
    exact aeval_mem _ W₀.γ hstab R _ (hSemi y hy)
  have hL : Lifts S ((ℓ : ℤ_[ℓ]) ^ (eW + Formalism.LIFT.eU ℓ M s (JSet jumps M))) :=
    wachLatticeUnramified_statement ℓ A B M u hp hφX hγX hγQ D₀ D₁ D₂ W₀ W₁ W₂ S eW s (JSet jumps M) hs h2 hv
      (zero_notMem_JSet jumps M) h1 (regulator_bound_for_x ℓ A B M D₀ W₀ hRX) h3
      (regulator_bound_for_l ℓ A B M D₀ W₀ hRL hNT) hCK hRS
  intro κ hκ
  obtain ⟨κ₁, hκ₁, h⟩ := finiteClassesLift_holds ℤ_[ℓ] A B M D₀ D₁ D₂ W₀ W₁ W₂ S H₁ H₂ cl₁ cl₂ Hf₁ Hf₂ g eW _
    hNat hC1 ⟨hC2, by rw [hp]; exact hInt₂⟩ hL κ hκ
  refine ⟨κ₁, hκ₁, ?_⟩
  rw [h, hp, ← pow_add]
  congr 2
  simp only [eUB, Formalism.LIFT.eU]
  ring
end Formalism.RepresentationBoundsCohomology.N2
