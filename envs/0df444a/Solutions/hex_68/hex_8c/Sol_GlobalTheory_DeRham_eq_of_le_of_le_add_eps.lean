-- Prove2me | solution 1 for GlobalTheory.DeRham.eq_of_le_of_le_add_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:31.88942+00:00
-- url     : https://prove2.me/submissions/d7f86c6d-f478-4aaa-aa48-716b28bfd456

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
namespace GlobalTheory.DeRham
theorem _root_.solution {R : Type} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module (DualNumber R) M] {F G : Submodule (DualNumber R) M} (hF : ∃ N, IsCompl F N) (h1 : G ≤ F)
    (h2 : ∀ x ∈ F, ∃ y ∈ G, ∃ z : M, x = y + (DualNumber.eps : DualNumber R) • z) : F = G := by
  refine le_antisymm (fun x hx => ?_) h1
  obtain ⟨N, hN⟩ := hF
  have ee : ∀ z : M, (DualNumber.eps : DualNumber R) • (DualNumber.eps : DualNumber R) • z = 0 :=
    fun z => by rw [smul_smul, DualNumber.eps_mul_eps, zero_smul]
  have step : ∀ x ∈ F, ∃ y ∈ G, ∃ w ∈ F, x = y + (DualNumber.eps : DualNumber R) • w := fun x hx => by
    obtain ⟨y, hy, z, rfl⟩ := h2 x hx
    have hz : z ∈ F ⊔ N := hN.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨zF, hzF, zN, hzN, rfl⟩ := Submodule.mem_sup.1 hz
    have hmem : (DualNumber.eps : DualNumber R) • zN ∈ F := by
      have e : (DualNumber.eps : DualNumber R) • zN =
          (y + (DualNumber.eps : DualNumber R) • (zF + zN)) - y - (DualNumber.eps : DualNumber R) • zF := by
        rw [smul_add]; abel
      rw [e]; exact sub_mem (sub_mem hx (h1 hy)) (F.smul_mem _ hzF)
    have h0 : (DualNumber.eps : DualNumber R) • zN = 0 :=
      (Submodule.disjoint_def.1 hN.disjoint) _ hmem (N.smul_mem _ hzN)
    exact ⟨y, hy, zF, hzF, by rw [smul_add, h0, add_zero]⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := step x hx
  obtain ⟨y', hy', w', -, rfl⟩ := step w hw
  rw [smul_add, ee, add_zero]
  exact G.add_mem hy (G.smul_mem _ hy')
end GlobalTheory.DeRham
