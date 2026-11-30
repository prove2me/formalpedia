-- Prove2me | solution 1 for GlobalTheory.Cyc.exists_form_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:47:24.915631+00:00
-- url     : https://prove2.me/submissions/e153361f-dcce-48ba-8e1f-e255a2ada452

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Theorems.hex_1b.hex_5a.Thm_GlobalTheory_Cyc_exists_form_extending_coord
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
variable {G R F L O : Type} [Group G] [TopologicalSpace G] [CommRing R] [Field F] [Field L]
  [Algebra F L] [CommRing O] [Algebra O L] [TopologicalSpace L] [Algebra R O]
namespace GlobalTheory.Cyc
theorem _root_.solution [IsDomain R] [Algebra R F] [IsFractionRing R F]
    (hc : ∀ c : R, algebraMap O L (algebraMap R O c) = algebraMap F L (algebraMap R F c))
    (T : LocLat G F L O) {ι : Type} :
    letI := Module.compHom ↥T.L.T (algebraMap R O)
    ∀ (b : Module.Basis ι R ↥T.L.T) (i : ι),
      ∃ φ : T.V →ₗ[F] F, ∀ x : ↥T.L.T, φ x.1 = algebraMap R F (b.repr x i) := by
  intro b i
  let _ : Module R ↥T.L.T := Module.compHom ↥T.L.T (algebraMap R O)
  let _ : Module R T.V := Module.compHom T.V (algebraMap R F)
  have : IsScalarTower R F T.V := ⟨fun r c v => by
    show (r • c) • v = algebraMap R F r • (c • v)
    rw [Algebra.smul_def, mul_smul]⟩
  let f : ↥T.L.T →ₗ[R] T.V :=
    { toFun := fun x => x.1
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        show algebraMap R O r • x.1 = algebraMap R F r • x.1
        rw [← algebraMap_smul L (algebraMap R O r) x.1, hc, algebraMap_smul] }
  exact exists_form_extending_coord b f Subtype.val_injective i
end GlobalTheory.Cyc
