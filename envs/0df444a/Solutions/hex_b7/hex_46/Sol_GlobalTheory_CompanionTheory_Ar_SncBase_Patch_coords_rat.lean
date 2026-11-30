-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.coords_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:15.723055+00:00
-- url     : https://prove2.me/submissions/177bf26f-9e4b-42e0-aaf8-08a3b92547bc

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution {F R : Type} [Field F] [Algebra ℚ F] [Algebra.FormallyEtale ℚ F] [CommRing R]
    [Algebra F R] [Algebra ℚ R] [IsScalarTower ℚ F R] {e : ℕ} (z : Fin e → R)
    (h1 : LinearIndependent R fun i => KaehlerDifferential.D F R (z i))
    (h2 : Submodule.span R (Set.range fun i => KaehlerDifferential.D F R (z i)) = ⊤) :
    LinearIndependent R (fun i => KaehlerDifferential.D ℚ R (z i)) ∧
      Submodule.span R (Set.range fun i => KaehlerDifferential.D ℚ R (z i)) = ⊤ := by
  haveI : Subsingleton (Ω[F⁄ℚ]) := inferInstance
  have hinj : Function.Injective (KaehlerDifferential.map ℚ F R R) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℚ F R x).1 hx
    have hall : ∀ y : TensorProduct F R Ω[F⁄ℚ], y = 0 := fun y => by
      induction y with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    rw [hall y, map_zero]
  let E := LinearEquiv.ofBijective (KaehlerDifferential.map ℚ F R R)
    ⟨hinj, KaehlerDifferential.map_surjective ℚ F R⟩
  let b := Module.Basis.mk h1 h2.ge
  let b' := b.map E.symm
  have hb : (fun i => KaehlerDifferential.D ℚ R (z i)) = b' := by
    funext i
    simp only [b', b, Module.Basis.map_apply, Module.Basis.mk_apply]
    rw [LinearEquiv.eq_symm_apply]
    exact (KaehlerDifferential.map_D ℚ F R R (z i)).trans (by simp)
  rw [hb]
  exact ⟨b'.linearIndependent, b'.span_eq⟩
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
