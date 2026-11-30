-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.cnt_tube_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:26:19.343071+00:00
-- url     : https://prove2.me/submissions/c06d9549-054e-405c-bc99-8d3fb3f8eb0b

import Definitions.hex_b9.hex_f8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ApplyMemSmulOfMemAutSub
import Definitions.hex_d1.hex_7b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardQuotInfNeZero
import Definitions.hex_b8.hex_65.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomCongr
import Definitions.hex_25.hex_97.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeVdLeOne
import Definitions.hex_87.hex_bc.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralAtLocF
import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Theorems.hex_a2.hex_17.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_DA_apply_mem
import Theorems.hex_1d.hex_f7.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_tube_eq
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_5b.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_index_tube
import Theorems.hex_4d.hex_ca.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_mem_fixS
import Theorems.hex_4b.hex_74.Thm_Formalism_HermitianLattices_Ext_L3_exists_isom_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hd : IsTotPosDef h) {A₀ : Submodule (𝓞 K) V}
    (hA₀ : Submodule.IsLattice K A₀) (hA₀i : Formalism.HermitianLatticesTheory.IsIntegralLat h A₀) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : n ≠ 0) {x : V} (hxA : x ∈ locF 𝔭 A₀)
    (hx : h x x = algebraMap F K (n : F))
    {J k : ℕ} (hJ : 4 * vF 𝔭 n + eA h (locF 𝔭 A₀) 𝔭 + 1 ≤ J) (hJk : J ≤ k)
    {C : Subgroup (V ≃ₗ[K] V)} (hC : C ≤ autSub h (locF 𝔭 A₀))
    (hΓ : ∀ g ∈ autSub h (locF 𝔭 A₀), (∀ z ∈ locF 𝔭 A₀,
      g z - z ∈ ((extP K 𝔭) ^ (J - 2 * vF 𝔭 n) • locF 𝔭 A₀ : Submodule (𝓞 K) V)) → g ∈ C) :
    cnt h (locF 𝔭 A₀) 𝔭 k n (tube (autSub h (locF 𝔭 A₀)) (locF 𝔭 A₀) 𝔭 J x) *
        C.relIndex (autSub h (locF 𝔭 A₀) ⊓ fixS x) =
      C.relIndex (autSub h (locF 𝔭 A₀)) * cnt h (locF 𝔭 A₀) 𝔭 k n (tube C (locF 𝔭 A₀) 𝔭 J x) := by
  set A := locF 𝔭 A₀ with hA
  have hidx := index_tube (autSub h A) (stabB h A 𝔭 J x) C (autSub h A ⊓ fixS x)
    (fun g hg => hg.1) hC
    (by
      rintro g ⟨hg, hgx⟩
      refine ⟨hg, ?_⟩
      rw [mem_fixS.mp hgx, sub_self]
      exact zero_mem _)
    (by
      rintro s ⟨hs1, hs2⟩
      have hsi := inv_mem hs1
      have hx' : h (s⁻¹ x) (s⁻¹ x) = algebraMap F K (n : F) := by rw [hsi.1, hx]
      have hd' : x - s⁻¹ x ∈ ((extP K 𝔭) ^ J • A : Submodule (𝓞 K) V) := by
        have := DA.apply_mem_smul hsi.2 _ hs2
        rwa [map_sub, ← LinearEquiv.mul_apply, inv_mul_cancel, DA.one_app] at this
      obtain ⟨γ, hγ1, hγ2, hγ3⟩ := exists_isom_congr hK hF hs hd hA₀ hA₀i h𝔭 hn
        (DA.apply_mem hsi.2 hxA) hxA hx' hx hJ hd'
      refine ⟨γ * s⁻¹, ⟨mul_mem hγ1 hsi, ?_⟩, ?_⟩
      · change (γ * s⁻¹) x = x
        rw [LinearEquiv.mul_apply, hγ3]
      · rw [inv_mul_cancel_right]
        exact hΓ γ hγ1 hγ2)
  rw [cnt_tube_eq hA₀ h𝔭 n hxA hJk le_rfl, cnt_tube_eq hA₀ h𝔭 n hxA hJk hC, mul_right_comm, hidx,
    mul_assoc]
end Formalism.HermitianLattices.Ext.L3.LIOrb
