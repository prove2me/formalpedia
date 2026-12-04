-- Prove2me | solution 1 for GlobalTheory.serre_finiteness_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:56:00.79035+00:00
-- url     : https://prove2.me/submissions/0f79a4d0-031f-4f64-854a-aeff97a73401

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_4b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteGrCechHomology
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_8d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSaturationOfPowSmulMem
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Theorems.hex_78.hex_2f.Thm_GlobalTheory_Twist_finite_ratioEval_iff
import Theorems.hex_b6.hex_96.Thm_GlobalTheory_ProjSpace_secPull_coord_of_isFinite
import Theorems.hex_27.hex_fa.Thm_GlobalTheory_serre_of_isFinite
import Theorems.hex_45.hex_4e.Thm_GlobalTheory_IsAmpleLB_eventually_subsingleton_coh_twist
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_isGradedMap_subtype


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter DirectSum
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.ProjSpace (secRatio)
open GlobalTheory
open QCoh Twist ProjSpace
namespace GlobalTheory
theorem _root_.solution (R : Type) [CommRing R] [IsNoetherianRing R] (X : Scheme.{0})
    [Algebra R Γ(X, ⊤)] (F : X.Modules) [IsFiniteQC F] :
    (∀ (L : LB X) (ι : Type) [Finite ι] (x : ι → L.Sec), L.IsLB → ⨆ i, nonzeroLocus (x i) = ⊤ →
      (∀ i, IsAffineOpen (nonzeroLocus (x i))) →
      (∀ i, Module.Finite (ratioEval R x i).range Γ(X, nonzeroLocus (x i))) →
      (∃ M : Submodule (MvPolynomial ι R) (GammaStar R x F ⊤), M.FG ∧
        M.IsHomogeneous (gammaGrading R x F ⊤) ∧
        (∀ s : Finset ι, s.Nonempty → ∀ n : ℤ, Function.Bijective
          (homLocMap (isGradedMap_subtype (gammaGrading R x F ⊤) M) s n)) ∧
        ∀ [LinearOrder ι] (n : ℤ),
          Nonempty (cech R (twistZ F L n) ⊤ (fun j => nonzeroLocus (x j)) ≅
            grCech ι (grSub (gammaGrading R x F ⊤) M) n)) ∧
      (∀ (n : ℤ) (p : ℕ), Module.Finite R (coh (twistZ F L n) p)) ∧
      ∀ᶠ n : ℤ in atTop, ∀ p, 0 < p → Subsingleton (coh (twistZ F L n) p)) ∧
    ∀ f : X ⟶ Sp R,
      (∀ r, algebraMap R Γ(X, ⊤) r = f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) →
      (∀ (N : ℕ) (φ : X ⟶ PSpace R N), IsFinite φ ∨ IsClosedImmersion φ →
        φ ≫ PSpace.str R N = f →
        ⨆ i, nonzeroLocus (secPull (coord R N i) φ) = ⊤ ∧
        (∀ i, IsAffineOpen (nonzeroLocus (secPull (coord R N i) φ))) ∧
        (∀ i, Module.Finite (ratioEval R (fun j => secPull (coord R N j) φ) i).range
          Γ(X, nonzeroLocus (secPull (coord R N i) φ))) ∧
        (∀ (n : ℤ) (p : ℕ), Module.Finite R (coh (twistZ F ((O1 R N).pull φ) n) p)) ∧
        ∀ᶠ n : ℤ in atTop, ∀ p, 0 < p → Subsingleton (coh (twistZ F ((O1 R N).pull φ) n) p)) ∧
      (IsProjOver f ∨ (IsProper f ∧ ∃ A : LB X, IsAmpleLB A) →
        (∀ p, Module.Finite R (coh F p)) ∧
        (∀ M : LB X, M.IsLB → ∀ p, Module.Finite R (coh (twist F M) p)) ∧
        ∀ L : LB X, IsAmpleLB L →
          (∀ (n : ℤ) (p : ℕ), Module.Finite R (coh (twistZ F L n) p)) ∧
          (∀ᶠ n : ℤ in atTop, ∀ p, 0 < p → Subsingleton (coh (twistZ F L n) p)) ∧
          ∀ᶠ n : ℕ in atTop, ∀ p, 0 < p → Subsingleton (coh (twist F (lbPow L n)) p)) := by
  refine ⟨fun L ι _ x hL hc ha h => ?_, fun f hf => ⟨fun N φ hφ e => ?_, fun h => ?_⟩⟩
  · have h' := fun i => (finite_ratioEval_iff R x i).2 (h i)
    exact ⟨exists_fg_cech_iso_grCech R x F hL hc ha h', finite_coh_twistZ R x F hL hc ha h',
      eventually_subsingleton_coh_twistZ R x F hL hc ha h'⟩
  · have : IsFinite φ := hφ.elim id fun _ => inferInstance
    have h := secPull_coord_of_isFinite hf φ e
    exact ⟨h.1, fun i => (h.2 i).1, fun i =>
      (finite_ratioEval_iff R (fun j => secPull (coord R N j) φ) i).1 (h.2 i).2,
      serre_of_isFinite hf F φ e⟩
  · obtain ⟨_, A, hA⟩ := h.elim isProper_and_exists_isAmpleLB_of_isProjOver id
    have H (M : LB X) (hM : M.IsLB) (p : ℕ) : Module.Finite R (coh (twist F M) p) :=
      have := isFiniteQC_twist (F := F) hM
      hA.finite_coh hf _ p
    exact ⟨hA.finite_coh hf F, H, fun L hL => ⟨fun n => H _ (isLB_lbZPow hL.isLB n),
      hL.eventually_subsingleton_coh_twistZ hf F, hL.eventually_subsingleton_coh_twist hf F⟩⟩
end GlobalTheory
