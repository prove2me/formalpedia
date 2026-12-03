-- Prove2me | solution 1 for Formalism.L2.G.Model.bePerfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:08.922608+00:00
-- url     : https://prove2.me/submissions/766db382-a89e-4b17-9e08-ed9ff2213d07

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Theorems.hex_c7.hex_00.Thm_Formalism_L2_G_Model_mem_span_of_coord
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_47.Thm_Formalism_L2_G_Model_elementary_divisor_basis
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution : BePerfect := by
  intro p n' W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w h m r lam0 hd e he
  have hw := w_ne h
  have hp := p_eq h
  set c : Kf := algebraMap O Kf w with hc
  set A : ℤ := Ar r lam0 with hA
  have hpA : (p : Kf) ^ A * c ^ (-A) = c ^ A := by
    rw [hp, ← zpow_natCast c 2, ← zpow_mul, ← zpow_add₀ hw]
    congr 1
    push_cast
    ring
  have first : ∀ G, G ∈ Re' p ι σ w r lam0 e ↔
      ∀ F ∈ Re p ι σ w r lam0 e, be p r lam0 F G ∈ Set.range (algebraMap O Kf) := by
    intro G
    constructor
    · rintro ⟨ψ, hψ, rfl⟩ F ⟨z, hz, rfl⟩
      have e2 : be p r lam0 ((LinearMap.restrictScalars O ((LinearMap.lsmul Kf _) (c ^ (-A)))) z)
          ((LinearMap.restrictScalars O ((LinearMap.lsmul Kf _) (c ^ (-A)))) ψ) = ψ z := by
        show (c ^ (-A) • ψ) (((p : Kf) ^ A) • (c ^ (-A) • z)) = ψ z
        rw [LinearMap.smul_apply, map_smul, map_smul, smul_smul, smul_smul, mul_assoc, hpA,
          ← zpow_add₀ hw, neg_add_cancel, zpow_zero, one_smul]
      rw [e2]
      exact hψ z hz
    · intro hG
      refine ⟨c ^ A • G, ?_, ?_⟩
      · intro z hz
        have h1 := hG (c ^ (-A) • z) ⟨z, hz, rfl⟩
        have e2 : be p r lam0 (c ^ (-A) • z) G = (c ^ A • G) z := by
          show G (((p : Kf) ^ A) • (c ^ (-A) • z)) = (c ^ A • G) z
          rw [smul_smul, hpA, map_smul, LinearMap.smul_apply]
        rw [← e2]
        exact h1
      · show c ^ (-A) • (c ^ A • G) = G
        rw [smul_smul, ← zpow_add₀ hw, neg_add_cancel, zpow_zero, one_smul]
  refine ⟨first, fun F => ⟨fun hF G hG => (first G).1 hG F hF, fun hF => ?_⟩⟩
  obtain ⟨I, hI, x, π, -, -, -, -, c5, c6⟩ := elementary_divisor_basis h m r lam0 hd e he
  rw [← c5]
  apply mem_span_of_coord x _ (fun i => zpow_ne_zero _ hw)
  intro i
  have h1 := hF ((c ^ (-order r lam0 (π i)) * (p : Kf) ^ (-π i)) • x.coord i)
    (by rw [← c6]; exact Submodule.subset_span ⟨i, rfl⟩)
  have e2 : be p r lam0 F ((c ^ (-order r lam0 (π i)) * (p : Kf) ^ (-π i)) • x.coord i) =
      (c ^ (-order r lam0 (π i)))⁻¹ * x.coord i F := by
    show ((c ^ (-order r lam0 (π i)) * (p : Kf) ^ (-π i)) • x.coord i) (((p : Kf) ^ A) • F) = _
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [hp, ← zpow_natCast c 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_neg]
    congr 1
    unfold order
    push_cast
    ring
  rw [← e2]
  exact h1
end Formalism.L2.G.Model
