-- Prove2me | solution 1 for GlobalTheory.FrameGen.trait_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:02:05.19857+00:00
-- url     : https://prove2.me/submissions/a62c80b3-887b-4e98-a9db-a4fb0d3c7718

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_FrameGen_gs_top
import Theorems.hex_93.hex_87.Thm_GlobalTheory_FrameGen_trait_matrix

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
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
variable {U : Z.Opens} {m n : ℕ} {b : Fin m → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))}
variable {R : Type} [CommRing R] [IsDomain R] {x : Sp (FractionRing R) ⟶ Z}
  {f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))}
namespace GlobalTheory.FrameGen
theorem _root_.solution (hL : L.IsLB) {b : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))}
    (hb : TraitBasis G L N U b) (hx : Set.range x ⊆ abLocus G) (hf : IsFrame G L N x f)
    {xU : Over.mk x ⟶ Over.mk U.ι} {M : GL (Fin n) Γ(Sp (FractionRing R), ⊤)} (hM : Rel G L N xU b (𝟙 _) f M.val)
    {W : Type} [CommRing W] [IsDomain W] [IsLocalRing W] (hW : CDvr W) (φ : R →+* W)
    (gam : FractionRing R →+* FractionRing W) (hg : ∀ r, gam (algebraMap R _ r) = algebraMap W _ (φ r))
    {χ : Sp W ⟶ Z} (h : spMap gam ≫ x = jK W ≫ χ) (χU : Over.mk χ ⟶ Over.mk U.ι) :
    ∃ u : Γ(Sp W, ⊤)ˣ, ∀ z, gm (spMap gam) z ⊤ (Matrix.GeneralLinearGroup.det M) = gm (jK W) z ⊤ u := by
  obtain ⟨M', P', e₁, -, e⟩ := trait_matrix hL hb hx hf hM hW φ gam hg h χU
  refine ⟨(Matrix.isUnit_det_of_right_inverse e₁).unit, fun z => Units.ext ?_⟩
  rw [← gs_unit _ z ⊤ trivial, ← gs_unit _ z ⊤ trivial, gs_top, gs_top, IsUnit.unit_spec]
  have e' := congrArg Matrix.det e
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det] at e'
  exact congrArg (gT (𝟙 _) z) e'
end GlobalTheory.FrameGen
