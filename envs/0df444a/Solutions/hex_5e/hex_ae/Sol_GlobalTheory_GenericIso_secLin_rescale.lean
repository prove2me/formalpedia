-- Prove2me | solution 1 for GlobalTheory.GenericIso.secLin_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:39.930626+00:00
-- url     : https://prove2.me/submissions/152203d3-44c6-4abb-ba59-ab67e1a71cc5

import Mathlib
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelIso
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExpandsGOfGenericRel
import Theorems.hex_68.hex_c6.Thm_GlobalTheory_GenericIso_cst_mul_eq
import Theorems.hex_54.hex_ea.Thm_GlobalTheory_GenericIso_cst_comp_eq
import Theorems.hex_97.hex_84.Thm_GlobalTheory_GenericIso_sval_scale_const
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_FieldBaseChange_secLin_iff_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericIso
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.RigidSections GlobalTheory.FamFieldPull GlobalTheory.ExpGTrans
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory.GenericIso
theorem _root_.solution (hL : L.IsLB) {R F : Type} [CommRing R] [Field F] (ρ : R →+* F)
    {φ₁ : K' → (Y' ⟶ X)} {ε₁ : K' → ℤ} {s₁ : LB.Sec (LB.LinComb L φ₁ ε₁)} {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    {n : ℕ} {s : Fin n → LB.Sec (LB.LinComb L φ ε)} {h : Y' ⟶ Y} (p : Y ⟶ Spec (CommRingCat.of R))
    {π : Y' ⟶ Spec (CommRingCat.of F)} (hp : h ≫ p = π ≫ Spec.map (CommRingCat.ofHom ρ)) {c : Fin n → F}
    (a : Fin n → R) (ha : ∀ i, ρ (a i) ≠ 0) (H : GeneratorPullback.SecLin L φ₁ ε₁ s₁ φ ε s h (fun i => scal π (c i))) :
    GeneratorPullback.SecLin L φ₁ ε₁ s₁ φ ε (fun i => SecOps.secScale (scal p (a i)) (s i)) h
      (fun i => scal π (c i / ρ (a i))) := by
  refine (FieldBaseChange.secLin_iff_val hL _ _ _ _).2 fun y J hJ => ?_
  rw [(FieldBaseChange.secLin_iff_val hL _ _ _ _).1 H y J hJ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sval_scale_const _ _ _ _ _ hJ, ExpInt.gs_scal, ExpInt.gs_scal, Category.assoc, hp, ← Category.assoc, cst_comp_eq,
    ← _root_.mul_assoc, ← cst_mul_eq, div_mul_cancel₀ _ (ha i)]
end GlobalTheory.GenericIso
