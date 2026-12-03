-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.exists_mReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:21:29.483836+00:00
-- url     : https://prove2.me/submissions/5d3d981b-4204-47a1-913e-4b7de7a2f4c3

import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_4e.hex_33.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountEqSum
import Theorems.hex_77.hex_22.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_card_fib
import Theorems.hex_b1.hex_5c.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_cut_props
import Theorems.hex_48.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_exists_reps
import Theorems.hex_25.hex_78.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_gmap_extOf_inv
import Theorems.hex_08.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_orb_equiv
import Theorems.hex_0d.hex_3b.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_through_smul
import Theorems.hex_ec.hex_db.Thm_Formalism_HermitianLattices_Ext_L3_OrbitRepresentatives_exists_reps
import Theorems.hex_75.hex_68.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_cut_gmap_extOf
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps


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
variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm) (hd : IsTotPosDef h)
    (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : n ≠ 0) (hx : h S.x₀ S.x₀ = algebraMap F K (n : F))
    {s : Finset (Submodule (𝓞 K) V')} (hsr : IsLocReps S L 𝔭 s) : ∃ R, IsMReps S L 𝔭 s R := by
  have hfin : {M | M ∈ MSet S L 𝔭 ∧ S.cut M ∈ s}.Finite := by
    have hsub : {M | M ∈ MSet S L 𝔭 ∧ S.cut M ∈ s} ⊆
        ⋃ T ∈ s, {M | M ∈ MSet S L 𝔭 ∧ S.cut M = T} := by
      rintro M ⟨h1, h2⟩
      exact Set.mem_biUnion h2 ⟨h1, rfl⟩
    refine (Set.Finite.biUnion s.finite_toSet fun T hT => ?_).subset hsub
    obtain ⟨hT1, -, hT3⟩ := hsr.1 T hT
    rw [← card_fib S L 𝔭 hT1] at hT3
    exact Nat.finite_of_card_ne_zero hT3
  have hcov : ∀ M ∈ MSet S L 𝔭, ∃ t ∈ {M | M ∈ MSet S L 𝔭 ∧ S.cut M ∈ s},
      ∃ g' ∈ Formalism.HermitianLatticesTheory.isom h', Formalism.HermitianLatticesTheory.gmap (SplitBAux.extOf S g') t = M := by
    intro M hM
    obtain ⟨⟨g, hg, rfl⟩, hxM⟩ := hM
    obtain ⟨a, b, c⟩ := OrbF.cut_props hK hF hs hd S hL hLi h𝔭 hg hxM
    obtain ⟨T₀, ⟨hT₀, g', hg', e⟩, -⟩ := hsr.2 _ a b c
    refine ⟨Formalism.HermitianLatticesTheory.gmap (SplitBAux.extOf S g'⁻¹) (Formalism.HermitianLatticesTheory.gmap g (locF 𝔭 L)),
      ⟨OrbF.through_smul hs S (inv_mem hg') ⟨⟨g, hg, rfl⟩, hxM⟩, ?_⟩, g', hg',
      OrbF.gmap_extOf_inv S g' _⟩
    rw [StabilizerLattices.cut_gmap_extOf, ← e, ← autSub_gmap_mul, inv_mul_cancel, autSub_gmap_one]
    exact hT₀
  exact OrbF.exists_reps _ (OrbF.orb_equiv S) (MSet S L 𝔭) _ hfin hcov
end Formalism.HermitianLattices.Ext.L3.LIOrb
