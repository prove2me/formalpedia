-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.GoodGenusOrbits.isClassReps_filter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:10:56.824462+00:00
-- url     : https://prove2.me/submissions/fb269e80-8142-4309-8ffb-7493b6927c1d

import Definitions.hex_87.hex_bc.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralAtLocF
import Definitions.hex_05.hex_4e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralLatOfForall
import Theorems.hex_73.hex_c3.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_Good_nonempty
import Theorems.hex_76.hex_b8.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_Good_of_genus
import Theorems.hex_ad.hex_98.Thm_Formalism_HermitianLatticesTheory_genusBasic
import Theorems.hex_17.hex_18.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_isLattice_cut
import Theorems.hex_50.hex_70.Thm_Formalism_HermitianLattices_Ext_L3_VecSplit_isSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.HermitianLattices.Ext.L3.SplitA
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.GoodGenusOrbits
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
open UnimodularLocalization GoodPrimeTerms SplitBAux
namespace Formalism.HermitianLattices.Ext.L3.GoodGenusOrbits
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L)
    {s' : Finset (Submodule (𝓞 K) V')} (hs' : IsFibReps S L s')
    {M : Submodule (𝓞 K) V'} (hM : Good F S L M)
    [DecidablePred fun Λ' : Submodule (𝓞 K) V' => Formalism.HermitianLatticesTheory.SameGenus h' M Λ'] :
    Formalism.ThetaLiftIndependence.IsClassReps h' M (s'.filter fun Λ' => Formalism.HermitianLatticesTheory.SameGenus h' M Λ') := by
  obtain ⟨he, hi, -⟩ :=
    Formalism.HermitianLatticesTheory.genusBasic (𝓞 K) K V' h' (S.isSymm hs) Formalism.HermitianLatticesTheory.star_algebraMap_ringOfIntegers_mem_range
  constructor
  · intro Λ' hΛ'
    rw [Finset.mem_filter] at hΛ'
    obtain ⟨Λ, hΛ, -, rfl⟩ := hs'.1 Λ' hΛ'.1
    exact ⟨StabilizerLattices.isLattice_cut S hΛ.1, hΛ'.2⟩
  · intro M₁ hM₁
    obtain ⟨Λ₀, ⟨hΛ₀, g, hg, e⟩, hu⟩ :=
      hs'.2 M₁ ((hM.of_genus hK hF hs hM₁).nonempty hK hF hs hd hL hLi)
    refine ⟨Λ₀, ⟨Finset.mem_filter.mpr ⟨hΛ₀, ?_⟩, g, hg, e⟩, ?_⟩
    · have h1 := hi Λ₀ g hg
      rw [e] at h1
      exact he.trans hM₁.2 (he.symm h1)
    · rintro Λ₁ ⟨h1, h2⟩
      exact hu Λ₁ ⟨(Finset.mem_filter.mp h1).1, h2⟩
end Formalism.HermitianLattices.Ext.L3.GoodGenusOrbits
