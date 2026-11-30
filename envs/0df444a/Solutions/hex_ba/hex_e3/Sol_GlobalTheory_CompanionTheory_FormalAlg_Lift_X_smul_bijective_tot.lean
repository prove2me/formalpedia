-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.X_smul_bijective_tot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:17:12.134757+00:00
-- url     : https://prove2.me/submissions/82b2654c-19f8-4316-b5d3-c15197b23ac8

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_41.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedModuleSystemRestrictionStatement
import Definitions.hex_82.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformKernelStatement
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformCokernelStatement
import Definitions.hex_fb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsKernelLiftStatement
import Definitions.hex_17.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFirstCohomologyKernelsExist
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_e9.hex_bd.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_X_smul_bijective
import Theorems.hex_8e.hex_20.Thm_GlobalTheory_GrSum_X_smul_bijective
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open TowerAx
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ} {ρ : Fin g → R}
  {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)]
  {res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S'}
  {p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S}
  {mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S}
  (H : TowerAx ρ res p mm)
  (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S) fun j t => mm j e t S)
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution
    (h9 : ∀ i e t S, i ∈ S → Function.Bijective (mm i e t S)) (i : ι) (S : Finset ι) (hi : i ∈ S) :
    Function.Bijective fun m : H.Tot hc S =>
      (MvPolynomial.X i : MvPolynomial ι (MvPolynomial (Fin g) R)) • m := by
  have hS : S.Nonempty := ⟨i, hi⟩
  refine (H.ops hc S).X_smul_bijective i fun e t => ⟨fun a b h => ?_, fun b => ?_⟩
  · exact Subtype.ext ((h9 i (e + 1) t S hi).1 (congrArg Subtype.val h))
  · obtain ⟨a, ha⟩ := (h9 i (e + 1) t S hi).2 (b : T (e + 1) (t + 1) S)
    refine ⟨⟨a, (mem_Ks hS).2 ((h9 i e t S hi).1 ?_)⟩, Subtype.ext ha⟩
    rw [← H.p_mm i e t S a hS, ha, (mem_Ks hS).1 b.2, map_zero]
end GlobalTheory.CompanionTheory.FormalAlg.Lift
