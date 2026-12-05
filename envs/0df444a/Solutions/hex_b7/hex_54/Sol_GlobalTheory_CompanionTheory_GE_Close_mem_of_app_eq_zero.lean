-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.mem_of_app_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:28:35.81686+00:00
-- url     : https://prove2.me/submissions/952d7d81-e22c-4e07-9228-682e7a18c6ed

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_1e.hex_ee.Thm_GlobalTheory_CompanionTheory_GE_Close_appLE_fromSpec
import Theorems.hex_07.hex_99.Thm_GlobalTheory_CompanionTheory_GE_Close_fromSpec_comp_over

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
variable {R : Type} [CommRing R] (I : Ideal R) [X.Over (Spec (.of R))]
theorem solution (e : ℕ) (U : X.affineOpens) (a : Γ(X, U.1))
    (ha : (pullback.fst (X ↘ Spec (.of R)) (thick R I e)).app U.1 a = 0) :
    a ∈ Ideal.map (toFunctions (A := R) U.1) (I ^ (e + 1)) := by
  have hU : IsAffineOpen U.1 := U.2
  set 𝔞 := Ideal.map (toFunctions (A := R) U.1) (I ^ (e + 1)) with h𝔞
  let v : R ⧸ I ^ (e + 1) →+* Γ(X, U.1) ⧸ 𝔞 :=
    Ideal.quotientMap 𝔞 (toFunctions (A := R) U.1) Ideal.le_comap_map
  let q : CommRingCat.of Γ(X, U.1) ⟶ CommRingCat.of (Γ(X, U.1) ⧸ 𝔞) :=
    CommRingCat.ofHom (Ideal.Quotient.mk 𝔞)
  let t : Spec (.of (Γ(X, U.1) ⧸ 𝔞)) ⟶ X := Spec.map q ≫ hU.fromSpec
  have hw : t ≫ (X ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom v) ≫ thick R I e := by
    simp only [t, Category.assoc, fromSpec_comp_over hU, ← Spec.map_comp]
    rfl
  let l := pullback.lift t (Spec.map (CommRingCat.ofHom v)) hw
  have hl : l ≫ pullback.fst (X ↘ Spec (.of R)) (thick R I e) = t := pullback.lift_fst _ _ _
  have hh : ⊤ ≤ t ⁻¹ᵁ U.1 := by
    intro z _
    change (Spec.map q ≫ hU.fromSpec) z ∈ U.1
    rw [Scheme.Hom.comp_apply]
    exact hU.range_fromSpec.le ⟨_, rfl⟩
  have e1 : ∀ (g : Spec (.of (Γ(X, U.1) ⧸ 𝔞)) ⟶ X) (hg : l ≫ pullback.fst (X ↘ Spec (.of R)) (thick R I e) = g)
      (h : ⊤ ≤ g ⁻¹ᵁ U.1), g.appLE U.1 ⊤ h a = 0 := by
    rintro _ rfl h
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply, ha, map_zero]
  have e2 := e1 t hl hh
  rw [show t.appLE U.1 ⊤ hh = _ from appLE_fromSpec hU q hh, CommRingCat.comp_apply] at e2
  have e3 : q a = 0 := by
    apply (ConcreteCategory.injective_of_mono_of_preservesPullback (Scheme.ΓSpecIso _).inv)
    rw [e2, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.1 e3
