-- Prove2me | solution 1 for GlobalTheory.SS.PowLocus.exists_basicOpen_eq_of_pullPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:24:17.74172+00:00
-- url     : https://prove2.me/submissions/310ef6fc-4e71-4244-a041-8ea206b7d724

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
import Theorems.hex_46.hex_5a.Thm_GlobalTheory_SS_PowLocus_exists_basicOpen_eq
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_MulPull_HasGen_of_formEq
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
theorem _root_.solution {Y Z : Scheme.{0}} {L : LB Y} (hL : L.IsLB) (ν : Z ⟶ Y)
    {F P : Y ⟶ Y} {a b : ℤ} (hab : a < b) (h₁ : PullPow F L a) (h₂ : PullPow P L b)
    (h : ν ≫ F = ν ≫ P) (n : ℕ) (s : LB.Sec (pw (L.pull ν) n)) :
    ∃ f : Γ(Z, ⊤), Z.basicOpen f = Out.nonzeroLocus s := by
  have h₁' : MulPull.HasGen L (K := Fin 2) ![F, 𝟙 _] ![1, -a] := h₁
  have h₂' : MulPull.HasGen L (K := Fin 2) ![P, 𝟙 _] ![1, -b] := h₂
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_pos.2 hab).le
  have hm0 : 0 < m := by omega
  obtain ⟨t, ht⟩ : MulPull.HasGen L (K := PUnit) (fun _ => ν) (fun _ => (m : ℤ)) :=
    ((h₁'.pull ν).mul (h₂'.pull ν).inv).of_formEq hL fun U _ u => by
      rw [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two, Fintype.prod_unique, ← hm]
      change u (ν ≫ F) ^ (1 : ℤ) * u (ν ≫ 𝟙 _) ^ (-a) * (u (ν ≫ P) ^ (-1 : ℤ) * u (ν ≫ 𝟙 _) ^ (- -b)) = _
      rw [h, Category.comp_id]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module
  refine exists_basicOpen_eq (pull_isLB hL ν) m n hm0 t.s (fun i j => (ht i j).trans ?_) s.f s.compat
  refine congrArg₂ (· * ·) ?_ rfl
  have key : ∀ (U : Type) [CommGroup U] (g : PUnit.{1} → U),
      ∏ k, g k ^ (m : ℤ) = (∏ k, g k ^ (1 : ℤ)) ^ (m : ℤ) := fun U _ g => by simp
  exact key _ fun k => res (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ : PUnit.{1} => ν) i k))
    (inf_le_right.trans (LB.wchart_le L (fun _ : PUnit.{1} => ν) j k)) :
      LB.wchart L (fun _ : PUnit.{1} => ν) i ⊓ LB.wchart L (fun _ : PUnit.{1} => ν) j ≤
        ν ⁻¹ᵁ (L.U (i k) ⊓ L.U (j k))) (pullU ν _ (L.g (i k) (j k)))
end GlobalTheory.SS.PowLocus
