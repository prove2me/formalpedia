-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF.mem_tube_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:31:00.89788+00:00
-- url     : https://prove2.me/submissions/2d53fc9c-6445-46d3-a471-792949cd39ac

import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_97.hex_51.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ConjMemAutSub
import Theorems.hex_88.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_gmap_smul
import Theorems.hex_8d.hex_32.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_conj_mem_autSub
import Theorems.hex_ff.hex_b2.Thm_P2M_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_conj_mem_autSub__b1b53b92a341
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change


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
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF
theorem _root_.solution {g : V ≃ₗ[K] V} (hg : g ∈ Formalism.HermitianLatticesTheory.isom h) (A : Submodule (𝓞 K) V)
    (𝔭 : Ideal (𝓞 F)) (J : ℕ) (x y : V) :
    g y ∈ tube (autSub h (Formalism.HermitianLatticesTheory.gmap g A)) (Formalism.HermitianLatticesTheory.gmap g A) 𝔭 J x ↔
      y ∈ tube (autSub h A) A 𝔭 J (g.symm x) := by
  constructor
  · rintro ⟨u, hu, hm⟩
    refine ⟨g⁻¹ * u * g, conj_mem_autSub' hg hu, ?_⟩
    rw [← gmap_smul, Formalism.HermitianLatticesTheory.isomAct_mem_gmap, map_sub, g.symm_apply_apply] at hm
    change y - g.symm (u (g (g.symm x))) ∈ _
    rwa [g.apply_symm_apply]
  · rintro ⟨u, hu, hm⟩
    refine ⟨g * u * g⁻¹, conj_mem_autSub hg hu, ?_⟩
    rw [← gmap_smul, Formalism.HermitianLatticesTheory.isomAct_mem_gmap]
    change g.symm (g y - g (u (g.symm x))) ∈ _
    rwa [← map_sub, g.symm_apply_apply]
end Formalism.HermitianLattices.Ext.L3.LIOrb.OrbF
