-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.extension_class_is_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:58:06.419147+00:00
-- url     : https://prove2.me/submissions/57357644-bf9c-4cb4-a495-f1836bbdeefb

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
theorem _root_.solution : StatExtCocycle := by
  unfold StatExtCocycle
  intro ℓ _ A _ _ B M D _ _ _ _ W H _ _ cl κ E e hD hlift
  obtain ⟨x, hxN, hx⟩ := hlift E.e E.e_mem
  have hπφ : E.S.π.f (E.Wp.φ x - x) = 0 := by
    rw [map_sub, E.S.π.φ_comm, hx, map_smul, E.φe, sub_self]
  have hπγ : E.S.π.f (E.Wp.γ x - x) = 0 := by
    rw [map_sub, E.S.π.γ_comm, hx, map_smul, E.γe, sub_self]
  obtain ⟨y, hy⟩ := (E.S.exact _).1 hπφ
  obtain ⟨z, hz⟩ := (E.S.exact _).1 hπγ
  have hd : (W.γ y - y) - (W.φ z - z) = 0 := by
    apply E.S.ι_inj
    simp only [map_sub, map_zero, E.S.ι.γ_comm, E.S.ι.φ_comm, hy, hz, E.Wp.comm]
    abel
  have hZ : ((y, z) : D × D) ∈ W.Z1 := by
    show ((y, z) : D × D) ∈ LinearMap.ker ((W.γ - LinearMap.id).coprod (-(W.φ - LinearMap.id)))
    simp only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply]
    calc _ = (W.γ y - y) - (W.φ z - z) := by abel
      _ = 0 := hd
  have hQ : B.Q ^ M • y ∈ W.N := by
    apply E.S.sat
    rw [map_smul, hy, smul_sub]
    exact E.Wp.N.sub_mem (E.Wp.φ_N x hxN) (E.Wp.N.smul_mem _ hxN)
  obtain ⟨x', hx'N, hx'⟩ := E.Wp.γ_N x hxN
  have hπx' : E.S.π.f x' = 0 := by
    apply E.Wt.X_inj
    rw [← map_smul, ← hx', map_sub, E.S.π.γ_comm, hx, map_smul, E.γe, sub_self]
  obtain ⟨x₀, hx₀⟩ := (E.S.exact x').1 hπx'
  have hx₀N : x₀ ∈ W.N := E.S.sat x₀ (by rw [hx₀]; exact hx'N)
  have hzX : z = B.X • x₀ := by
    apply E.S.ι_inj
    rw [map_smul, hx₀, hz, hx']
  refine ⟨⟨(y, z), hZ⟩, ?_, ?_⟩
  · unfold WachMod.Cocycle WachMod.C1 WachMod.QInv WachMod.XN WachMod.d1
    exact ⟨⟨hQ, x₀, hx₀N, hzX⟩, hd⟩
  · exact hD ((ℓ : ℤ_[ℓ]) ^ e) x ⟨(y, z), hZ⟩ hx hy hz
end Formalism.RepresentationBoundsCohomology.N2
