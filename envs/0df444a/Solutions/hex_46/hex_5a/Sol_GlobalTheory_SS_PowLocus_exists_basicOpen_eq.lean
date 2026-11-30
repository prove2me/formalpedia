-- Prove2me | solution 1 for GlobalTheory.SS.PowLocus.exists_basicOpen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:43.889222+00:00
-- url     : https://prove2.me/submissions/8e78dde1-0dec-4ed3-a694-961e3fd2e67f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_66.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuasiAffineSubgroupContainingTorusEqTorusStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_d1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionPullbackPowerLocusLe
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.PowLocus
open GlobalTheory.AbLaw
namespace GlobalTheory.SS.PowLocus
theorem _root_.solution {Y : Scheme.{0}} {M : LB Y} (hM : M.IsLB) (m n : ℕ) (hm : 0 < m)
    (t : ∀ i, Γ(Y, M.U i)ˣ) (e2 : ∀ i j, res (inf_le_left : M.U i ⊓ M.U j ≤ _) (t i) =
      M.g i j ^ (m : ℤ) * res inf_le_right (t j))
    (s : ∀ i, Γ(Y, M.U i)) (e1 : ∀ i j, rs Y (inf_le_left : M.U i ⊓ M.U j ≤ _) (s i) =
      (M.g i j ^ (n : ℤ)).val * rs Y inf_le_right (s j)) :
    ∃ f : Γ(Y, ⊤), Y.basicOpen f = ⨆ i, Y.basicOpen (s i) := by
  obtain ⟨f, hf, -⟩ := Y.sheaf.existsUnique_gluing' M.U ⊤ (fun _ => homOfLE le_top) hM.cover.ge
    (fun i => (s i ^ m * ((t i)⁻¹ ^ n).val : Γ(Y, M.U i))) (by
    intro i j
    change rs Y (inf_le_left : M.U i ⊓ M.U j ≤ _) (s i ^ m * ((t i)⁻¹ ^ n).val) =
      rs Y inf_le_right (s j ^ m * ((t j)⁻¹ ^ n).val)
    have e3 : ∀ {V W : Y.Opens} (h : W ≤ V) (u : Γ(Y, V)ˣ), rs Y h u.val = (res h u).val :=
      fun _ _ => rfl
    rw [map_mul, map_mul, e3, e3, map_pow, map_pow, map_pow, map_pow, map_inv, map_inv, e1, e2]
    rw [zpow_natCast, zpow_natCast, mul_pow, ← Units.val_pow_eq_pow_val, mul_right_comm, ← Units.val_mul,
      mul_comm _ (_ ^ m)]
    congr 2
    rw [mul_inv, mul_pow, ← _root_.mul_assoc, inv_pow, ← pow_mul, ← pow_mul, mul_comm n m,
      mul_inv_cancel, _root_.one_mul])
  refine ⟨f, ?_⟩
  have key : ∀ i, M.U i ⊓ Y.basicOpen f = Y.basicOpen (s i) := by
    intro i
    have h1 := Y.basicOpen_res f (homOfLE (le_top : M.U i ≤ ⊤)).op
    rw [← h1]
    refine (congrArg Y.basicOpen (hf i)).trans ?_
    beta_reduce
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hm, Y.basicOpen_of_isUnit (Units.isUnit _)]
    exact inf_eq_left.2 (Y.basicOpen_le _)
  simp only [← key]
  rw [← iSup_inf_eq, hM.cover, top_inf_eq]
end GlobalTheory.SS.PowLocus
