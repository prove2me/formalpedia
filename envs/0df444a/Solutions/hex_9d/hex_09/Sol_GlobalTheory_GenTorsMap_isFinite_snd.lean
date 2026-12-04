-- Prove2me | solution 1 for GlobalTheory.GenTorsMap.isFinite_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:49:07.659051+00:00
-- url     : https://prove2.me/submissions/cc991cab-2521-4203-a8f7-27f692fcbbb6

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullback
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenTorsMap
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.GenTorsMap
theorem _root_.solution {W : (Sp R).Opens} (hW : (W : Set (Sp R)).Nonempty) (N : Over W.toScheme)
    (hN : IsFinite N.hom) : IsFinite (pullback.snd (overW W N).hom (jK R)) := by
  have hr : Set.range (jK R) ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨w, hw⟩ := hW
    refine W.isOpen.stableUnderGeneralization ?_ hw
    refine (PrimeSpectrum.le_iff_specializes _ _).1 ?_
    intro r hr
    have h0 : algebraMap R (FractionRing R) r ∈ (z : PrimeSpectrum (FractionRing R)).asIdeal := hr
    rw [Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) z ⊥] at h0
    have : r = 0 := (IsFractionRing.to_map_eq_zero_iff).1 h0
    rw [this]; exact zero_mem _
  let l := IsOpenImmersion.lift W.ι (jK R) hr
  have hl : l ≫ W.ι = jK R := IsOpenImmersion.lift_fac _ _ _
  have P : IsPullback (pullback.fst (overW W N).hom (jK R)) (pullback.snd (overW W N).hom (jK R)) N.hom l := by
    have Q := IsPullback.of_hasPullback (overW W N).hom (jK R)
    refine ⟨⟨(cancel_mono W.ι).1 ?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => Q.lift s.fst s.snd ?_) (fun s => Q.lift_fst _ _ _) (fun s => Q.lift_snd _ _ _)
      (fun s m h1 h2 => Q.hom_ext (h1.trans (Q.lift_fst _ _ _).symm) (h2.trans (Q.lift_snd _ _ _).symm))⟩⟩
    · rw [Category.assoc, Category.assoc, hl]; exact Q.w
    · rw [← hl, ← Category.assoc, ← s.condition, Category.assoc]; rfl
  exact MorphismProperty.of_isPullback P hN
end GlobalTheory.GenTorsMap
