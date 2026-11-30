-- Prove2me | solution 1 for UpperTheory.cohomology_subsingleton_pos_of_strictly_henselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:06:29.95937+00:00
-- url     : https://prove2.me/submissions/92aca472-b6f5-4e60-9c44-4dfa1270e1b9

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_83.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIffStatement
import Definitions.hex_6f.hex_85.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologySubsingletonPosOfStrictlyHenselian
import Theorems.hex_49.hex_53.Thm_GlobalTheory_T_exists_etale_section_iff_henselian_and_isSepClosed
import Theorems.hex_92.hex_3b.Thm_GlobalTheory_T_positiveDegreeClasses_die_on_etaleCover
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
private theorem exists_section_of_etale (O : Type) [CommRing O] [HenselianLocalRing O]
    [IsSepClosed (IsLocalRing.ResidueField O)] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of O))
    [Etale f] [Surjective f] : ∃ s : Spec (CommRingCat.of O) ⟶ Y, s ≫ f = 𝟙 _ := by
  obtain ⟨y, hy⟩ := (Surjective.surj (f := f)) (⟨IsLocalRing.maximalIdeal O, inferInstance⟩ : PrimeSpectrum O)
  let U := Y.affineOpenCover
  obtain ⟨x, hx⟩ := U.covers y
  have hi : IsOpenImmersion (U.f (U.idx y)) := U.map_prop _
  let φ : CommRingCat.of O ⟶ U.X (U.idx y) := Spec.preimage (U.f (U.idx y) ≫ f)
  have hφ : Spec.map φ = U.f (U.idx y) ≫ f := Spec.map_preimage _
  have he : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  have hE : φ.hom.Etale := HasRingHomProperty.Spec_iff.mp he
  letI : Algebra O (U.X (U.idx y)) := φ.hom.toAlgebra
  haveI : Algebra.Etale O (U.X (U.idx y)) := hE
  have h1 : (Spec.map φ).base x = (⟨IsLocalRing.maximalIdeal O, inferInstance⟩ : PrimeSpectrum O) := by
    rw [hφ]
    change f (U.f (U.idx y) x) = _
    rw [hx, hy]
  let p : PrimeSpectrum (U.X (U.idx y)) := x
  obtain ⟨s, hs⟩ := (GlobalTheory.T.exists_etale_section_iff_henselian_and_isSepClosed O).mpr ⟨inferInstance, inferInstance⟩ (U.X (U.idx y)) p.asIdeal
    (congrArg PrimeSpectrum.asIdeal h1)
  refine ⟨Spec.map (CommRingCat.ofHom s.toRingHom) ≫ U.f (U.idx y), ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact s.commutes a
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (O : Type) [CommRing O], SH O → ∀ (F : Shv R) (n : ℤ), 0 < n → Subsingleton (H R (sp O) F n) := by
  intro R _ O _ hO F n hn
  obtain ⟨_, _⟩ := hO
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨Y, f, hf, hsurj, hx⟩ := GlobalTheory.T.positiveDegreeClasses_die_on_etaleCover R _ F n hn x
  obtain ⟨s, hs⟩ := exists_section_of_etale O f
  calc x = pull R (sch.map (s ≫ f)) F n x := by
        rw [hs, sch.map_id, pull_id]
    _ = 0 := by
        rw [sch.map_comp, pull_comp, hx, map_zero]
end UpperTheory
