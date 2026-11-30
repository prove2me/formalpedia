-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.ker_NDl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:56:28.688153+00:00
-- url     : https://prove2.me/submissions/95fe31d1-f4be-4e76-8722-23039f26493a

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Theorems.hex_64.hex_1a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_sum
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_smul_letter
import Theorems.hex_0d.hex_66.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_uniformizer_pow_dvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_indepO
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_letter_of_Nl
import Theorems.hex_b6.hex_16.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frame_exists
import Theorems.hex_7f.hex_82.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frobenius_uniformizer_pow_dvd
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_8b.hex_ab.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_of_ed612b93d57c
import Theorems.hex_4e.hex_73.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_smul_mem_N__dcd61c9ecbaa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (c : ZMod n) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T)
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) {x : W.DD T}
    (hx : x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T c) (h0 : Formalism.MainNotions.ArcLiftingSetup.cmpD W T x = 0) :
    Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1 x := by
  have hx' : x ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x := hx
  obtain ⟨d, b, hb⟩ := Formalism.MainNotions.UnusedSlot80.Relay2.frame_exists W T c hmod
  have hxi : Formalism.MainNotions.LiftingTheory.InNΔi W T c x :=
    Formalism.MainNotions.UnusedSlot80.Relay2.InNΔi_of W T c ⟨hx'.1, hx'.2.2⟩ hx'.2.1
  obtain ⟨a, ⟨ha, hxa⟩, -⟩ := hb.2 x hxi
  have hbN : ∀ k, b k ∈ W.N T := fun k => (hb.1 k).1.1
  have hbl : ∀ k, (letE c : LetA O n) • b k = b k := fun k =>
    Formalism.MainNotions.UnusedSlot80.ArcF.letter_of_Nl W T c (hb.1 k).2
  have hsum : ∑ k, algebraMap O LL (PowerSeries.constantCoeff ((a k) c)) •
      Formalism.MainNotions.ArcLiftingSetup.cmpD W T (b k) = 0 := by
    rw [← h0, hxa, cmpD_sum W T _ _ (fun k _ => (W.N T).smul_mem _ (hbN k))]
    exact Finset.sum_congr rfl fun k _ => (cmpD_smul_letter W T c (a k) (hbN k) (hbl k)).symm
  have hcc := Formalism.MainNotions.UnusedSlot80.ArcF.cmp_indepO W T h3 hmod c b hb _ hsum
  choose g hgΔ hg using fun k => frobenius_uniformizer_pow_dvd hR (ha k).1 (ha k).2 (hcc k)
  refine ⟨∑ k, g k • b k, Submodule.sum_mem _ fun k _ => (W.N T).smul_mem _ (hbN k),
    fun δ hδ => ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun k _ =>
      (Formalism.MainNotions.UnusedSlot80.SatW.smul_mem_NΔ W T (hgΔ k) (hb.1 k).1).2 δ hδ
  · rw [pow_one, hxa, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hg k, mul_smul]
end Formalism.MainNotions.N.Pv.LocalLengthBound
