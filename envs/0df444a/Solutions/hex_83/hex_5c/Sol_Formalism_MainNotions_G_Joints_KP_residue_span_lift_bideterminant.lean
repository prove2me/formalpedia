-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.residue_span_lift_bideterminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:36:37.054385+00:00
-- url     : https://prove2.me/submissions/642d0368-1e46-4326-b924-298cfcf4c749

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_a9.hex_9c.Thm_Formalism_MainNotions_G_Joints_KP_map_bideterminant
import Theorems.hex_16.hex_06.Thm_Formalism_MainNotions_G_Joints_KP_algebraMap_eq_inclusion_C
import Theorems.hex_41.hex_2a.Thm_Formalism_GM_GammaExpansion_IsPD_add
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_d1.hex_a5.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_add
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_6c.hex_4d.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_zero
import Theorems.hex_84.hex_2e.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_add
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_3c.hex_3a.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_zero
import Theorems.hex_da.hex_ae.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_add
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution (hB1 : BideterminantInHighestWeight) (hB2 : HBLin)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (r : ℕ) (ν : Fin (r + 1) → ℕ)
    (Q : MvPolynomial (Fin (r + 1) × Fin (r + 1)) (IsLocalRing.ResidueField O))
    (hQ : Q ∈ Submodule.span (IsLocalRing.ResidueField O)
      {f | ∃ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ r + 1) (I : ∀ k, Fin (sz k) → Fin (r + 1)),
        shapeDeg sz = ν ∧ f = bideterminant (IsLocalRing.ResidueField O) sz hsz I}) :
    ∃ Q' : MvPolynomial (Fin (r + 1) × Fin (r + 1)) O,
      io O (r + 1) (tr O (r + 1) Q') ∈ HB O r (ν 0) (fun i => ν i.succ) ∧
        MvPolynomial.map (IsLocalRing.residue O) Q' = Q := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, sz, hsz, I, hν, rfl⟩ := hx
    subst hν
    exact ⟨bideterminant O sz hsz I, hB1 O r K sz hsz I, map_bideterminant _ sz hsz I⟩
  | zero =>
    refine ⟨0, ?_, map_zero _⟩
    rw [map_zero, map_zero]
    exact (hB2 O r _ _).1
  | add x y _ _ hx hy =>
    obtain ⟨x', hx1, hx2⟩ := hx
    obtain ⟨y', hy1, hy2⟩ := hy
    refine ⟨x' + y', ?_, by rw [map_add, hx2, hy2]⟩
    rw [map_add, map_add]
    exact (hB2 O r _ _).2.1 _ hx1 _ hy1
  | smul a x _ hx =>
    obtain ⟨x', hx1, hx2⟩ := hx
    obtain ⟨a', rfl⟩ := IsLocalRing.residue_surjective a
    refine ⟨C a' * x', ?_, by rw [map_mul, map_C, hx2, smul_eq_C_mul]⟩
    have : tr O (r + 1) (C a' * x') = C a' * tr O (r + 1) x' := by
      rw [map_mul]
      congr 1
      exact (tr O (r + 1)).commutes a'
    rw [this, map_mul, ← algebraMap_eq_inclusion_C]
    exact (hB2 O r _ _).2.2 a' _ hx1
end Formalism.MainNotions.G.Joints.KP
