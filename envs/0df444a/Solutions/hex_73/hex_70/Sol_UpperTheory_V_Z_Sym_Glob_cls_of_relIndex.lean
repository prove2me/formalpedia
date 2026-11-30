-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.cls_of_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:10:58.197409+00:00
-- url     : https://prove2.me/submissions/80972286-6355-41da-88ad-a7f471754a69

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_79.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (U U' : Subgroup G) (h : U'.relIndex U ≠ 0)
    (hS : ∃ S : Finset G, ∀ g, ∃ γ, ∃ s ∈ S, ∃ u ∈ U, g = ι γ * s * u) :
    ∃ S : Finset G, ∀ g, ∃ γ, ∃ s ∈ S, ∃ u ∈ U', g = ι γ * s * u := by
  classical
  obtain ⟨S, hS⟩ := hS
  haveI : (U'.subgroupOf U).FiniteIndex := ⟨h⟩
  haveI : Finite (U ⧸ U'.subgroupOf U) := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (U ⧸ U'.subgroupOf U)
  refine ⟨(S ×ˢ (Finset.univ.image (fun q : U ⧸ U'.subgroupOf U => ((Quotient.out q : U) : G)))).image
    (fun p => p.1 * p.2), fun g => ?_⟩
  obtain ⟨γ, s, hs, u, hu, rfl⟩ := hS g
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (U'.subgroupOf U) (⟨u, hu⟩ : U)
  refine ⟨γ, s * ((Quotient.out (QuotientGroup.mk (⟨u, hu⟩ : U) : U ⧸ U'.subgroupOf U) : U) : G), ?_,
    ((k : U) : G)⁻¹, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨(s, _), Finset.mem_product.2 ⟨hs, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  · exact U'.inv_mem (Subgroup.mem_subgroupOf.1 k.2)
  · rw [hk]
    simp [mul_assoc]
end UpperTheory.V.Z.Sym.Glob
