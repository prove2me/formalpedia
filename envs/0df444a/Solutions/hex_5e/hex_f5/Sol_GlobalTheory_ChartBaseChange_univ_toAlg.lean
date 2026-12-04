-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.univ_toAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:12:07.777102+00:00
-- url     : https://prove2.me/submissions/7ab0f3c1-3203-4a33-9a52-2fdcedd9a5fb

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
import Theorems.hex_5b.hex_bc.Thm_GlobalTheory_ChartBaseChange_sp_sp
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_ChartBaseChange_jetZero_eq
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_ChartBaseChange_aug_jetZero
import Theorems.hex_8f.hex_85.Thm_GlobalTheory_ChartBaseChange_ker_aug_pow
import Theorems.hex_55.hex_54.Thm_GlobalTheory_ChartBaseChange_zero_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {V V' : Type} [CommRing V] [CommRing V']
namespace GlobalTheory.ChartBaseChange
theorem _root_.solution (G : Over (Sp V)) [GrpObj G] (κ : Type) (z : GlobalTheory.PowGerm.JetPts G κ)
    (hz : GlobalTheory.PowGerm.IsUnivJ G κ z) :
    (∀ m, algOverHom (jetTruncR V κ m) ≫ toAlg (z (m + 1)) = toAlg (z m)) ∧
    (∀ m, algOverHom (jetZeroR V κ m) ≫ toAlg (z m) = toUnit _ ≫ η[G]) ∧
    ∀ (κ' : Type) (m : ℕ) (y : algOver V (JetR V κ' m) ⟶ G),
      algOverHom (jetZeroR V κ' m) ≫ y = toUnit _ ≫ η[G] →
      ∃! ψ : JetR V κ m →ₐ[V] JetR V κ' m,
        (∀ j, jetZeroR V κ' m (ψ (zR m j)) = 0) ∧ y = algOverHom ψ ≫ toAlg (z m) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨fun m => ?_, fun m => ?_, fun κ' m y hy => ?_⟩
  · apply Over.OverMorphism.ext
    exact congrArg CommaMorphism.left (h1 m)
  · apply Over.OverMorphism.ext
    have h := congrArg CommaMorphism.left (h2 m)
    change spMap _ ≫ (z m).left = (spMap (algebraMap V V) ≫ 𝟙 _) ≫ η[G].left at h
    change spMap ((asJet (jetZeroR V κ m)) : Jet V κ m →+* Jet V κ 0) ≫ (z m).left =
      spMap (algebraMap V (Jet V κ 0)) ≫ η[G].left
    rw [jetZero_eq, AlgHom.comp_toRingHom, ← sp_sp, Category.assoc, h, Category.comp_id, ← Category.assoc, sp_sp]
    rfl
  · let y' : overAt (𝟙 (Sp V)) (Jet V κ' m) ⟶ G := ofAlg (A := Jet V κ' m) y
    have hy' : Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetAug : Jet V κ' m →ₐ[V] V) ≫ y' = 1 := by
      apply Over.OverMorphism.ext
      have h := congrArg CommaMorphism.left hy
      change spMap ((asJet (jetZeroR V κ' m)) : Jet V κ' m →+* Jet V κ' 0) ≫ (y' : overAt (𝟙 (Sp V)) (Jet V κ' m) ⟶ G).left =
        spMap (algebraMap V (Jet V κ' 0)) ≫ η[G].left at h
      change spMap ((jetAug : Jet V κ' m →ₐ[V] V) : Jet V κ' m →+* V) ≫ (y' : overAt (𝟙 (Sp V)) (Jet V κ' m) ⟶ G).left =
        (spMap (algebraMap V V) ≫ 𝟙 _) ≫ η[G].left
      rw [← aug_jetZero, AlgHom.comp_toRingHom, ← sp_sp, Category.assoc, h, Category.comp_id, ← Category.assoc,
        spMap_comp_alg]
    obtain ⟨ψ, ⟨a1, a2⟩, hu⟩ := h3 (Jet V κ' m) jetAug m (ker_aug_pow κ' m) _ hy'
    refine ⟨ψ, ⟨(zero_iff ψ).2 a1, ?_⟩, fun ψ' h' => hu ψ' ⟨(zero_iff ψ').1 h'.1, ?_⟩⟩
    · apply Over.OverMorphism.ext
      exact congrArg CommaMorphism.left a2
    · apply Over.OverMorphism.ext
      exact congrArg CommaMorphism.left h'.2
end GlobalTheory.ChartBaseChange
