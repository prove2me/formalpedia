-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.rational_points_map_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:28:44.401819+00:00
-- url     : https://prove2.me/submissions/c1e0297c-9752-4c5b-a13a-a8f1b4c53a69

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_3a.hex_19.Def_Formalism_CoboundaryTransfers_WachBridges
import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree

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
theorem _root_.solution : StatRatSurj := by
  unfold StatRatSurj
  intro ℓ _ A _ _ B M D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ S H₁ H₂ _ _ _ _ cl₁ cl₂ Hf₁ Hf₂ g e₁ hp hnat hcoc hherr honto hlift
  unfold Formalism.CoboundaryTransfers.RatSurj
  intro y z hyz
  have memZ : ∀ a b : D₂, W₂.γ a - a - (W₂.φ b - b) = 0 → ((a, b) : D₂ × D₂) ∈ W₂.Z1 := by
    intro a b h
    show ((a, b) : D₂ × D₂) ∈ LinearMap.ker ((W₂.γ - LinearMap.id).coprod (-(W₂.φ - LinearMap.id)))
    simp only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply]
    calc _ = W₂.γ a - a - (W₂.φ b - b) := by abel
      _ = 0 := h
  have hyz' := hyz
  unfold WachMod.Cocycle WachMod.C1 WachMod.QInv WachMod.XN WachMod.d1 at hyz'
  obtain ⟨⟨hQ₂, n₂, hn₂, hz₂⟩, hd₂⟩ := hyz'
  have hκ : cl₂ ⟨(y, z), memZ y z hd₂⟩ ∈ Hf₂ := hcoc _ hyz
  obtain ⟨k, κ₁, hκ₁, hgk⟩ := honto _ hκ
  obtain ⟨⟨⟨y₁, z₁⟩, hZ₁⟩, hpr₁c, hpr₁⟩ := hlift κ₁ hκ₁
  have hc₁ := hpr₁c
  unfold WachMod.Cocycle WachMod.C1 WachMod.QInv WachMod.XN WachMod.d1 at hc₁
  obtain ⟨⟨hQ₁', n₁, hn₁, hz₁'⟩, hd₁'r⟩ := hc₁
  have hz₁ : z₁ = B.X • n₁ := hz₁'
  have hd₁ : W₁.γ y₁ - y₁ - (W₁.φ z₁ - z₁) = 0 := hd₁'r
  have hQ₁ : B.Q ^ M • y₁ ∈ W₁.N := hQ₁'
  have hd₁' : W₂.γ (S.π.f y₁) - S.π.f y₁ - (W₂.φ (S.π.f z₁) - S.π.f z₁) = 0 := by
    have h := congrArg S.π.f hd₁
    simpa [map_sub, S.π.γ_comm, S.π.φ_comm] using h
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[ℓ], c = (ℓ : ℤ_[ℓ]) ^ (e₁ + k) := ⟨_, rfl⟩
  have hcP : W₂.Cocycle (S.π.f y₁ - c • y) (S.π.f z₁ - c • z) := by
    unfold WachMod.Cocycle WachMod.C1 WachMod.QInv WachMod.XN WachMod.d1
    refine ⟨⟨?_, S.π.f n₁ - c • n₂, W₂.N.sub_mem (S.π.N_le _ hn₁) (W₂.N.smul_of_tower_mem c hn₂), ?_⟩, ?_⟩
    · rw [smul_sub, ← map_smul, smul_comm (B.Q ^ M) c y]
      exact W₂.N.sub_mem (S.π.N_le _ hQ₁) (W₂.N.smul_of_tower_mem c hQ₂)
    · rw [hz₁, hz₂, map_smul, smul_sub, smul_comm c B.X n₂]
    · calc W₂.γ (S.π.f y₁ - c • y) - (S.π.f y₁ - c • y) - (W₂.φ (S.π.f z₁ - c • z) - (S.π.f z₁ - c • z))
          = (W₂.γ (S.π.f y₁) - S.π.f y₁ - (W₂.φ (S.π.f z₁) - S.π.f z₁)) -
              c • (W₂.γ y - y - (W₂.φ z - z)) := by
            rw [map_sub, map_sub, map_smul, map_smul]
            simp only [smul_sub]
            abel
        _ = 0 := by rw [hd₁', hd₂, smul_zero, sub_zero]
  have hcl : cl₂ (⟨(S.π.f y₁, S.π.f z₁), memZ _ _ hd₁'⟩ - c • ⟨(y, z), memZ y z hd₂⟩) = 0 := by
    rw [map_sub, map_smul, ← hnat ⟨(y₁, z₁), hZ₁⟩ ⟨(S.π.f y₁, S.π.f z₁), memZ _ _ hd₁'⟩
      (by first | rfl | simp [Formalism.CoboundaryTransfers.Hom.f2]), hpr₁, map_smul, hgk, hc, pow_add, mul_smul, sub_self]
  have hcob := hherr _ hcP hcl
  unfold WachMod.IsCob1 at hcob
  obtain ⟨x, hxN, hx1, hx2⟩ := hcob
  change S.π.f y₁ - c • y = W₂.φ x - x at hx1
  change S.π.f z₁ - c • z = W₂.γ x - x at hx2
  refine ⟨e₁ + k, y₁, z₁, hpr₁c, x, hxN, ?_, ?_⟩
  · rw [hp, ← hc, ← hx1]
    abel
  · rw [hp, ← hc, ← hx2]
    abel
end Formalism.RepresentationBoundsCohomology.N2
