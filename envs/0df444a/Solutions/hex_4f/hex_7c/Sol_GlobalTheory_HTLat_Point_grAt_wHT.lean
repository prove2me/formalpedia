-- Prove2me | solution 1 for GlobalTheory.HTLat.Point.grAt_wHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:40:35.313684+00:00
-- url     : https://prove2.me/submissions/d164fd32-b8b8-45c7-a750-7c370c9516cb

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Definitions.hex_87.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateFreeOfCard
import Definitions.hex_37.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectivePairTOfLev
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_HtCharOfIsUnit
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Theorems.hex_f9.hex_de.Thm_GlobalTheory_HTLat_Point_fg_wHT
import Theorems.hex_c4.hex_c1.Thm_GlobalTheory_HTLat_Point_exists_smul_mem_latTQuot
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f1.hex_1a.Thm_GlobalTheory_HTLat_AdaptedFrame_notMem_step
import Theorems.hex_d1.hex_2e.Thm_GlobalTheory_HTLat_exists_grAt_eq
import Theorems.hex_02.hex_c8.Thm_GlobalTheory_HTLat_mem_step_succ
import Theorems.hex_35.hex_52.Thm_GlobalTheory_HTLat_step_mono
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
open GlobalTheory.HTLat.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Algebra ℤ_[p] C]
variable [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C]
variable {J : Type} [DecidableEq J] {σ : J → Λ →+* O} (h : IsSplitting (embC C σ))
variable [IsAlgClosed C] [CharZero C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable {P} {N j : ℕ}
namespace GlobalTheory.HTLat.Point
theorem _root_.solution (i : J) (F : P.Frame (σ i) N j) (k : Fin N) (hk : (k : ℕ) < j) :
    ∃ c : C, c ≠ 0 ∧
      grAt C (P.wHT h i) F.f k = Submodule.span O {c • (step C F.f k).mkQ (F.f k)} ∧
      grNorm v (P.wHT h i) F.f k = (v c)⁻¹ := by
  obtain ⟨a, ha, hT⟩ := exists_smul_mem_latTQuot h i F k
  have hW : F.f k ∈ P.eigW (σ i) := (step_mono F.f hk).trans F.step_j.le (mem_step_succ F.f k)
  refine exists_grAt_eq P.integers (P.fg_wHT h i) F.f k (F.notMem_step k) ha
    (Submodule.zero_mem _) ?_
  rw [add_zero]
  exact Submodule.mem_inf.2 ⟨hT, (P.eigW (σ i)).smul_mem a hW⟩
end GlobalTheory.HTLat.Point
