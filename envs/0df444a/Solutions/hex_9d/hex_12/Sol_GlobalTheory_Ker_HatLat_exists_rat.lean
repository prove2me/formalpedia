-- Prove2me | solution 1 for GlobalTheory.Ker.HatLat.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:43.968461+00:00
-- url     : https://prove2.me/submissions/ffbfa85a-9deb-4455-bfa8-8dbc52f99c37

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Theorems.hex_19.hex_a8.Thm_GlobalTheory_Ker_HatLat_exists_common
import Theorems.hex_58.hex_95.Thm_GlobalTheory_Ker_HatLat_fT_mem
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_Ker_HatLat_eq_sum_of_fin
import Theorems.hex_69.hex_a2.Thm_GlobalTheory_Ker_HatLat_fT_algebraMap
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HatLat
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n r : ℕ}
variable {F}
variable {A : AddSubgroup (Matrix (Fin n) (Fin r) E)}
namespace GlobalTheory.Ker.HatLat
theorem _root_.solution (hden : ∀ y, ∃ N : ℕ, 0 < N ∧ N • y ∈ A) {u : Matrix (Fin r) (Fin n) (AF F ⊗[F] E)}
    (hu : u.map (infG F E) = 0) : ∃ y, u - fT F 1 y ∈ hatG F A := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let b := Module.finBasis F E
  obtain ⟨N, hN, hA⟩ := exists_common A (sgl b) fun p => hden _
  choose x a ha hx using fun p => (GlobalTheory.AdLat.strong_approximation_mod_nat F N hN).1 (co b p u)
  refine ⟨∑ p, x p • sgl b p, ?_⟩
  rw [eq_sum_of_fin b hu, map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [hx, map_add, LinearMap.add_apply, fT_algebraMap, add_sub_cancel_left, map_nsmul, LinearMap.smul_apply,
    ← map_nsmul]
  exact fT_mem (ha p) (hA p)
end GlobalTheory.Ker.HatLat
