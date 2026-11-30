-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.sum_oM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:47:38.799597+00:00
-- url     : https://prove2.me/submissions/60459e85-dee0-4e24-9b13-ae39bb106652

import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_4e.hex_33.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountEqSum
import Theorems.hex_77.hex_22.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_card_fib
import Theorems.hex_e8.hex_90.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_relIndex_stab
import Theorems.hex_0d.hex_3b.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_through_smul
import Theorems.hex_4b.hex_31.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_oM_ne_zero
import Theorems.hex_21.hex_5a.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_sum_relIndex_fibre
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_a4.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_isLattice_gmap
import Theorems.hex_75.hex_68.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_cut_gmap_extOf
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut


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
    (h𝔭 : 𝔭.IsMaximal) {s : Finset (Submodule (𝓞 K) V')} (hsr : IsLocReps S L 𝔭 s)
    {R : Finset (Submodule (𝓞 K) V)} (hR : IsMReps S L 𝔭 s R)
    (w : Submodule (𝓞 K) V' → ℝ) :
    ∑ M ∈ R, (oM S M : ℝ) * w (S.cut M) = ∑ T ∈ s, (fibLoc S L 𝔭 T : ℝ) * w T := by
  have key := @sum_relIndex_fibre (Formalism.HermitianLatticesTheory.isom h') _ _ _ (OrbF.actV S) (OrbF.actV' h') S.cut
    (fun g M => StabilizerLattices.cut_gmap_extOf S g.1 M) (MSet S L 𝔭)
    (fun g M hM => OrbF.through_smul hs S g.2 hM) R s hR.1
    (fun M hM => by
      obtain ⟨t, ⟨ht, g', hg', e⟩, huniq⟩ := hR.2 M hM
      exact ⟨t, ⟨ht, ⟨g', hg'⟩, e⟩, fun t' ht' => huniq t' ⟨ht'.1, ht'.2.choose.1, ht'.2.choose.2,
        ht'.2.choose_spec⟩⟩)
    (fun y hy y' hy' hg => by
      obtain ⟨g, e⟩ := hg
      obtain ⟨a, b, c⟩ := hsr.1 y' hy'
      exact (hsr.2 y' a b c).unique ⟨hy, g.1, g.2, e⟩ ⟨hy', 1, one_mem _, autSub_gmap_one _⟩)
    (fun M hM => by
      rw [OrbF.relIndex_stab hs]
      obtain ⟨⟨⟨g, hg, rfl⟩, hxM⟩, -⟩ := hR.1 M hM
      rw [LocalizedFibreSets.gmap_locF] at hxM ⊢
      exact oM_ne_zero hs S (LocalizedFibreSets.isLattice_gmap g hL) h𝔭 hxM) w
  calc ∑ M ∈ R, (oM S M : ℝ) * w (S.cut M) = _ :=
        Finset.sum_congr rfl fun M _ => by rw [← OrbF.relIndex_stab hs]
    _ = _ := key
    _ = _ := Finset.sum_congr rfl fun T hT => by rw [card_fib S L 𝔭 (hsr.1 T hT).1]
end Formalism.HermitianLattices.Ext.L3.LIOrb
