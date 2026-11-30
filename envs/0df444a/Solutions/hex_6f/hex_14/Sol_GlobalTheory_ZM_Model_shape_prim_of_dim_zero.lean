-- Prove2me | solution 1 for GlobalTheory.ZM.Model.shape_prim_of_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:07:24.051779+00:00
-- url     : https://prove2.me/submissions/3d134ab0-28ae-462c-97a5-9a3c209365bc

import Mathlib
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_ZM_Model_linComb_iso_triv
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
open Out.Inh
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {k : ℕ}
namespace GlobalTheory.ZM.Model
theorem _root_.solution {J : Type} {b : TBase o k} {R : Type} [CommRing R] {s : Sp R ⟶ Sp o} (t : TObj 0 k J b s)
    (Mat κ) (w w' : J) : t.Shape Mat κ ∧ t.Prim w w' := by
  haveI := isIso_of_dim_zero t.A t.ab t.dim
  letI := t.ab.comm
  obtain ⟨φ, h, hL, -, -⟩ := tmap_zero s t (𝟙 _)
  have hL' : LBIso t.L ((trivLB (Sp R)).pull φ) := hL
  have lb : ∀ {Y : Scheme.{0}} {K : Type} [Fintype K] (ψ : K → (Y ⟶ t.A.left)) (ε : K → ℤ),
      (LB.LinComb t.L ψ ε).IsLB := fun _ _ => DVR.linComb_isLB _ t.isLB _ _
  have lb' : ((trivLB (Sp R)).pull φ).IsLB := DVR.linComb_isLB _ (trivLB_isLB _) _ _
  refine ⟨fun j => ⟨fun i => Fin.elim0 i, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := linComb_iso_triv t.isLB hL' (K := Fin 2) ![𝟙 t.A.left, (t.act j).left] ![(κ : ℤ), -1] lb'
      (linComb_triv_g _ _)
    exact relAmple_pull h.1 (trivLB_isLB _) (lb _ _) ((isGen_iff u).1 hu) ⊤ (isAffineOpen_top _) (fun _ => trivial)
      (zeroPolAV (Sp R)).ample
  · apply Over.OverMorphism.ext
    rw [← cancel_mono t.A.hom, Over.w, Over.w]
  · exact LBIso.trans (lb _ _) (trivLB_isLB _) (lb _ _)
      (linComb_iso_triv t.isLB hL' _ _ (trivLB_isLB _) fun _ _ => rfl)
      (linComb_iso_triv t.isLB hL' _ _ (trivLB_isLB _) fun _ _ => rfl).symm
  · exact LBIso.trans t.isLB lb' (lb _ _) hL' (linComb_iso_triv t.isLB hL' _ _ lb' (linComb_triv_g _ _)).symm
end GlobalTheory.ZM.Model
