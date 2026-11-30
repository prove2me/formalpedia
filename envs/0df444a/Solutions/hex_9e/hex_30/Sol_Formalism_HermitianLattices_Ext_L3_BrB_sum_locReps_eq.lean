-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.BrB.sum_locReps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:41:51.840171+00:00
-- url     : https://prove2.me/submissions/ac6c364a-2714-4475-b16a-7f72cc6e6e5a

import Definitions.hex_05.hex_4e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralLatOfForall
import Definitions.hex_3e.hex_8f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SumLocRepsEq
import Theorems.hex_96.hex_43.Thm_P2M_Formalism_HermitianLattices_Ext_L3_BrB_localFactor_map__d589e579cc17
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_e4.hex_f9.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_fibLoc_gmap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero



set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.BrB
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.BrB
theorem _root_.solution (hs : h.IsSymm) (S : VecSplit h h') (L : Submodule (𝓞 K) V)
    (𝔭 : Ideal (𝓞 F)) {s s' : Finset (Submodule (𝓞 K) V')} (hsr : IsLocReps S L 𝔭 s)
    (hsr' : IsLocReps S L 𝔭 s') :
    ∑ T ∈ s, (fibLoc S L 𝔭 T : ℝ) * lamP h' T 𝔭 = ∑ T ∈ s', (fibLoc S L 𝔭 T : ℝ) * lamP h' T 𝔭 := by
  have ex : ∀ T ∈ s, ∃! T₀, T₀ ∈ s' ∧ ∃ g ∈ Formalism.HermitianLatticesTheory.isom h', Formalism.HermitianLatticesTheory.gmap g T₀ = T :=
    fun T hT => hsr'.2 T (hsr.1 T hT).1 (hsr.1 T hT).2.1 (hsr.1 T hT).2.2
  refine Finset.sum_bij (fun T hT => (ex T hT).choose) ?_ ?_ ?_ ?_
  · exact fun T hT => (ex T hT).choose_spec.1.1
  · intro T₁ h1 T₂ h2 e
    obtain ⟨g₁, hg₁, e₁⟩ := (ex T₁ h1).choose_spec.1.2
    obtain ⟨g₂, hg₂, e₂⟩ := (ex T₂ h2).choose_spec.1.2
    simp only at e
    rw [← e] at e₂
    have hu := hsr.2 T₂ (hsr.1 T₂ h2).1 (hsr.1 T₂ h2).2.1 (hsr.1 T₂ h2).2.2
    refine hu.unique ⟨h1, g₂ * g₁⁻¹, Subgroup.mul_mem _ hg₂ (Subgroup.inv_mem _ hg₁), ?_⟩
      ⟨h2, 1, Subgroup.one_mem _, autSub_gmap_one _⟩
    rw [← e₁, ← autSub_gmap_mul, mul_assoc, inv_mul_cancel, mul_one, e₂]
  · intro T₀ h0
    obtain ⟨T, ⟨hT, g, hg, e⟩, -⟩ :=
      hsr.2 T₀ (hsr'.1 T₀ h0).1 (hsr'.1 T₀ h0).2.1 (hsr'.1 T₀ h0).2.2
    refine ⟨T, hT, ?_⟩
    refine (ex T hT).unique (ex T hT).choose_spec.1 ⟨h0, g⁻¹, Subgroup.inv_mem _ hg, ?_⟩
    rw [← e, ← autSub_gmap_mul, inv_mul_cancel, autSub_gmap_one]
  · intro T hT
    obtain ⟨g, hg, e⟩ := (ex T hT).choose_spec.1.2
    conv_lhs => rw [← e, GoodGenusOrbits.fibLoc_gmap hs S L 𝔭 hg, localFactor_map' hg]
end Formalism.HermitianLattices.Ext.L3.BrB
