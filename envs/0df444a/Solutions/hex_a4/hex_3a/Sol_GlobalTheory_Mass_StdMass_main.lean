-- Prove2me | solution 1 for GlobalTheory.Mass.StdMass.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:55:47.31658+00:00
-- url     : https://prove2.me/submissions/b3f3b696-9e1d-49e5-bb7a-d68caacecd73

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_c5.hex_0e.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_FiniteDimensionalOfOrtho
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Theorems.hex_2c.hex_b6.Thm_GlobalTheory_Mass_StdMass_isSymm_of_ortho
import Theorems.hex_b3.hex_fb.Thm_Formalism_HermitianLatticesTheory_massBasic_mass_eq
import Theorems.hex_0b.hex_bf.Thm_Formalism_MainNotions_StandardLattice_mass_ortho
import Theorems.hex_cd.hex_70.Thm_Formalism_MainNotions_StandardLattice_stdLat_ortho
import Theorems.hex_b1.hex_08.Thm_ReciprocityTheory_ChartRestriction_L3_isLattice_of_ortho
import Theorems.hex_67.hex_97.Thm_ReciprocityTheory_ChartRestriction_L3_isTotPosDef_of_ortho
import Theorems.hex_ed.hex_22.Thm_ReciprocityTheory_ChartRestriction_L3_mass_pos_of_ortho
import Theorems.hex_14.hex_07.Thm_ReciprocityTheory_ChartRestriction_L3_stdForm_isSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
namespace GlobalTheory.Mass.StdMass
open NumberField Matrix in
open scoped ENNReal Classical in
private theorem massU_zero_eq_one (K : Type) [Field K] [NumberField K] [StarRing K] :
    _root_.Formalism.MainNotions.S.Cnt.massU K 0 = 1 := by
  have hsub : ∀ M N : Submodule (𝓞 K) (Fin 0 → K), M = N := fun M N => Subsingleton.elim M N
  haveI : Subsingleton ((Fin 0 → K) ≃ₗ[K] (Fin 0 → K)) :=
    ⟨fun f g => LinearEquiv.ext fun x => Subsingleton.elim _ _⟩
  have hlat : Submodule.IsLattice K (_root_.Formalism.MainNotions.S.Cnt.stdLat K 0) := _root_.ReciprocityTheory.ChartRestriction.L3.isLattice_of_ortho (_root_.Formalism.MainNotions.StandardLattice.stdLat_ortho K 0)
  have hgen : _root_.Formalism.MainNotions.S.Cnt.stdLat K 0 ∈ _root_.Formalism.HermitianLatticesTheory.genus (_root_.Formalism.MainNotions.S.Cnt.stdH K 0) (_root_.Formalism.MainNotions.S.Cnt.stdLat K 0) := by
    unfold _root_.Formalism.HermitianLatticesTheory.genus _root_.Formalism.HermitianLatticesTheory.SameGenus
    exact ⟨hlat, fun p _ => ⟨1, one_mem _, hsub _ _⟩⟩
  have hs : ∃ s, _root_.Formalism.ThetaLiftIndependence.IsClassReps (_root_.Formalism.MainNotions.S.Cnt.stdH K 0) (_root_.Formalism.MainNotions.S.Cnt.stdLat K 0) s := by
    refine ⟨{_root_.Formalism.MainNotions.S.Cnt.stdLat K 0}, ?_⟩
    unfold _root_.Formalism.ThetaLiftIndependence.IsClassReps
    refine ⟨fun M hM => ?_, fun M _ => ⟨_root_.Formalism.MainNotions.S.Cnt.stdLat K 0,
      ⟨Finset.mem_singleton_self _, 1, one_mem _, hsub _ _⟩,
      fun N hN => Finset.mem_singleton.mp hN.1⟩⟩
    rw [Finset.mem_singleton.mp hM]
    exact hgen
  have hchoose : hs.choose = {_root_.Formalism.MainNotions.S.Cnt.stdLat K 0} := by
    have hspec := hs.choose_spec
    unfold _root_.Formalism.ThetaLiftIndependence.IsClassReps at hspec
    obtain ⟨N, ⟨hN, -⟩, -⟩ := hspec.2 _ hgen
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨?_, fun M _ => hsub _ _⟩
    have hN' : N = _root_.Formalism.MainNotions.S.Cnt.stdLat K 0 := hsub _ _
    exact hN' ▸ hN
  have hcard : Nat.card (_root_.Formalism.ThetaLiftIndependence.autL (_root_.Formalism.MainNotions.S.Cnt.stdH K 0) (_root_.Formalism.MainNotions.S.Cnt.stdLat K 0)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨inferInstance, ⟨⟨1, ?_⟩⟩⟩
    unfold _root_.Formalism.ThetaLiftIndependence.autL
    exact ⟨one_mem _, hsub _ _⟩
  unfold _root_.Formalism.MainNotions.S.Cnt.massU
  rw [_root_.Formalism.HermitianLatticesTheory.massBasic_mass_eq _ _ hs, hchoose, Finset.sum_singleton, hcard]
  norm_num
end GlobalTheory.Mass.StdMass
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.StdMass
open NumberField Matrix
open scoped ENNReal Classical
namespace GlobalTheory.Mass.StdMass
namespace _root_.GlobalTheory.Mass.StdMass
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K]
    [StarRing K], _root_.Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ j : ℕ, (_root_.Formalism.MainNotions.S.Cnt.stdH K j).IsSymm ∧
      _root_.Formalism.HermitianLatticesTheory.IsOrthoLattice (_root_.Formalism.MainNotions.S.Cnt.stdH K j) (_root_.Formalism.MainNotions.S.Cnt.stdLat K j) j ∧ 0 < _root_.Formalism.MainNotions.S.Cnt.massU K j ∧ _root_.Formalism.MainNotions.S.Cnt.massU K 0 = 1 ∧
      ∀ (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
        (h : V →ₗ⋆[K] V →ₗ[K] K) (L : Submodule (𝓞 K) V), _root_.Formalism.HermitianLatticesTheory.IsOrthoLattice h L j →
        _root_.Formalism.HermitianLatticesTheory.mass h L = _root_.Formalism.MainNotions.S.Cnt.massU K j ∧ _root_.GlobalTheory.Mass.PD h := by
  intro K _ _ _ hK j
  have hsymm : (_root_.Formalism.MainNotions.S.Cnt.stdH K j).IsSymm := _root_.ReciprocityTheory.ChartRestriction.L3.stdForm_isSymm K j
  have hortho : _root_.Formalism.HermitianLatticesTheory.IsOrthoLattice (_root_.Formalism.MainNotions.S.Cnt.stdH K j) (_root_.Formalism.MainNotions.S.Cnt.stdLat K j) j := _root_.Formalism.MainNotions.StandardLattice.stdLat_ortho K j
  refine ⟨hsymm, hortho, ?_, massU_zero_eq_one K, fun V _ _ _ _ h L hL => ⟨?_, ?_⟩⟩
  · unfold _root_.Formalism.MainNotions.S.Cnt.massU
    exact _root_.ReciprocityTheory.ChartRestriction.L3.mass_pos_of_ortho hK hsymm hortho
  · exact (_root_.Formalism.MainNotions.StandardLattice.mass_ortho K hK j V h L hL).trans rfl
  · have hpos := _root_.ReciprocityTheory.ChartRestriction.L3.isTotPosDef_of_ortho hK (_root_.GlobalTheory.Mass.StdMass.isSymm_of_ortho hL) hL
    unfold _root_.ReciprocityTheory.ChartRestriction.L3.IsTotPosDef at hpos
    unfold _root_.GlobalTheory.Mass.PD
    exact fun τ x hx => hpos x hx τ
end _root_.GlobalTheory.Mass.StdMass
end GlobalTheory.Mass.StdMass
