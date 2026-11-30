-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.cyc_len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:37.477983+00:00
-- url     : https://prove2.me/submissions/f1cf2394-1a3e-4a7e-8075-268dcc6127d5

import Definitions.hex_8c.hex_59.Def_Formalism_WachLatticeTwists_HodgeTateChains_XiAdicFiltrationData
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_d5.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CycLen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Cy : Type)
    [AddCommGroup Cy] [Module O Cy] (c0 : Cy) (hc0 : ∀ y : Cy, ∃ a : O, y = a • c0)
    (P : Submodule O Cy) (a : O) (hP : ∀ x ∈ P, a • x = 0) :
    Module.length O P ≤ Module.length O (O ⧸ Ideal.span {a}) := by
  let φ : O →ₗ[O] Cy := LinearMap.toSpanSingleton O Cy c0
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (P.comap φ : Ideal O)).principal
  have hbmem : b • c0 ∈ P := by
    have : b ∈ (P.comap φ : Ideal O) := by rw [hb]; exact Submodule.mem_span_singleton_self b
    exact this
  let ψ : O →ₗ[O] P := LinearMap.toSpanSingleton O P ⟨b • c0, hbmem⟩
  have hψ : Function.Surjective ψ := by
    rintro ⟨p, hp⟩
    obtain ⟨r, rfl⟩ := hc0 p
    have hr : r ∈ (P.comap φ : Ideal O) := hp
    rw [hb, Submodule.mem_span_singleton] at hr
    obtain ⟨r', rfl⟩ := hr
    refine ⟨r', Subtype.ext ?_⟩
    simp [ψ, LinearMap.toSpanSingleton_apply, smul_smul]
  have hker : (Ideal.span {a} : Submodule O O) ≤ LinearMap.ker ψ := by
    rw [Ideal.span, Submodule.span_le, Set.singleton_subset_iff]
    show ψ a = 0
    apply Subtype.ext
    simpa [ψ, LinearMap.toSpanSingleton_apply] using hP _ hbmem
  exact Module.length_le_of_surjective (Submodule.liftQ _ ψ hker)
    (fun p => by
      obtain ⟨r, hr⟩ := hψ p
      exact ⟨Submodule.Quotient.mk r, by rw [Submodule.liftQ_apply]; exact hr⟩)
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
