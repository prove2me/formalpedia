-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Sh_dn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:13.741982+00:00
-- url     : https://prove2.me/submissions/13fced0a-9ed6-4d81-948d-19106e051182

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_b5.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_CompanionTheory_HopfC_bv_congr
import Theorems.hex_65.hex_1f.Thm_GlobalTheory_CompanionTheory_HopfC_bv_pr
import Theorems.hex_72.hex_8c.Thm_GlobalTheory_CompanionTheory_HopfC_prA_bv
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
    (v : Cn (box F) 0) :
    Sh F 0 (dn (box F) 0 v) = prA F (dl 0) (S0 F 0 v) - prA F (dl 1) (S0 F 0 v) := by
  have e0 : bv F ((sI (0 : Fin 1)).comp (dl 0)) ((Fin.predAboveOrderHom (0 : Fin 1)).comp (dl 0)) v =
      bv F ((dl (0 : Fin 2)).comp (cst 0 0)) OrderHom.id v :=
    bv_congr (fun i ↦ by
      fin_cases i
      rfl) (fun i ↦ Subsingleton.elim (α := Fin 1) _ _) v
  have e1 : bv F ((sI (0 : Fin 1)).comp (dl 1)) ((Fin.predAboveOrderHom (0 : Fin 1)).comp (dl 1)) v =
      bv F ((dl (1 : Fin 2)).comp (cst 0 0)) OrderHom.id v :=
    bv_congr (fun i ↦ by
      fin_cases i
      rfl) (fun i ↦ Subsingleton.elim (α := Fin 1) _ _) v
  have hS : Sh F 0 = (bv F (sI (0 : Fin 1)) (Fin.predAboveOrderHom (0 : Fin 1))).toLinearMap :=
    (Fin.sum_univ_one (M := Cn (box F) 1 →ₗ[R] Bi F 1 0)
      fun i : Fin 1 ↦ ((-1 : R) ^ (i : ℕ)) • (bv F (sI i) (Fin.predAboveOrderHom i)).toLinearMap).trans (by simp)
  have hd : dn (box F) 0 v = pr (box F) (dl 0) v - pr (box F) (dl 1) v := by
    rw [dn_eq]
    refine (Fin.sum_univ_two (M := Cn (box F) 1)
      fun i : Fin 2 ↦ ((-1 : R) ^ (i : ℕ)) • pr (box F) (dl i) v).trans ?_
    simp [sub_eq_add_neg]
  simp only [S0, prA_bv]
  rw [← e0, ← e1, hS, hd, AlgHom.toLinearMap_apply, map_sub, bv_pr, bv_pr]
end GlobalTheory.CompanionTheory.HopfC
