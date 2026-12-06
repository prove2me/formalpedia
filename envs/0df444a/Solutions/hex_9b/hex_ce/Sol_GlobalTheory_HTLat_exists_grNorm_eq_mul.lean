-- Prove2me | solution 1 for GlobalTheory.HTLat.exists_grNorm_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:26.001115+00:00
-- url     : https://prove2.me/submissions/f0ae4289-d4eb-44c0-b547-15fd33602dc2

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
import Theorems.hex_fd.hex_f0.Thm_GlobalTheory_HTLat_latNorm_smul
import Theorems.hex_90.hex_3b.Thm_GlobalTheory_HTLat_map_mkQ_step_succ
import Theorems.hex_02.hex_c8.Thm_GlobalTheory_HTLat_mem_step_succ
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {N : ℕ}
  (v : Valuation C ℝ≥0)
namespace GlobalTheory.HTLat
theorem _root_.solution {f f' : Fin N → U} (h : ∀ i, step C f' i = step C f i) (k : Fin N)
    (hk : f' k ∉ step C f' k) :
    ∃ c : C, c ≠ 0 ∧ ∀ La : Submodule O U, grNorm v La f' k = v c * grNorm v La f k := by
  have h1 : (step C f k).mkQ (f' k) ∈ Submodule.span C {(step C f k).mkQ (f k)} := by
    rw [← map_mkQ_step_succ, ← h (k + 1)]
    exact Submodule.mem_map_of_mem (mem_step_succ f' k)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← h] at hc
    exact hk hc
  refine ⟨c, hc0, fun La => ?_⟩
  have key : ∀ F' F : Submodule C U, step C f' k = F' → step C f' (k + 1) = F →
      grNorm v La f' k = latNorm v (grLat La F' F) (F'.mkQ (f' k)) := by
    rintro _ _ rfl rfl
    rfl
  rw [key _ _ (h _) (h _), ← hc, latNorm_smul v _ hc0]
  rfl
end GlobalTheory.HTLat
