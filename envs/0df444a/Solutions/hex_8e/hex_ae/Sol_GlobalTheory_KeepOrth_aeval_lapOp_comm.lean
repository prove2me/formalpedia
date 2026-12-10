-- Prove2me | solution 1 for GlobalTheory.KeepOrth.aeval_lapOp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:48:14.018093+00:00
-- url     : https://prove2.me/submissions/2ce5b8c0-d2b1-41b6-8445-df4fe8a66be9

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
import Definitions.hex_cd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacian
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Definitions.hex_a3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLImageBallMemNhds
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_bf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfOrthogonal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson Formalism.L2.Host
open Filter Topology GlobalTheory.HCAlpha GlobalTheory.ExpDeriv
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KeepOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} (μ : Measure (GA E a)) [μ.IsHaarMeasure] {ψ : GA E a → ℂ}
variable {V : Submodule ℂ (Sm E a)}
namespace GlobalTheory.KeepOrth
theorem _root_.solution (hl : ∀ X, ∀ φ ∈ V, lie E a X φ ∈ V) (T : V →ₗ[ℂ] Sm E a)
    (hT : ∀ X (φ : V), T ⟨_, hl X _ φ.2⟩ = lie E a X (T φ)) (p : Polynomial ℂ) (φ : V) :
    ∃ h : Polynomial.aeval (lapOp E a) p φ.1 ∈ V, T ⟨_, h⟩ = Polynomial.aeval (lapOp E a) p (T φ) := by
  let S : Subalgebra ℂ (Module.End ℂ (Sm E a)) :=
    { carrier := {z | ∀ φ : V, ∃ h : z φ.1 ∈ V, T ⟨_, h⟩ = z (T φ)}
      mul_mem' := fun {x y} hx hy φ => by
        obtain ⟨h1, e1⟩ := hy φ
        obtain ⟨h2, e2⟩ := hx ⟨_, h1⟩
        exact ⟨h2, e2.trans (congrArg x e1)⟩
      add_mem' := fun {x y} hx hy φ => by
        obtain ⟨h1, e1⟩ := hx φ
        obtain ⟨h2, e2⟩ := hy φ
        exact ⟨add_mem h1 h2, (map_add T ⟨_, h1⟩ ⟨_, h2⟩).trans (congrArg₂ (· + ·) e1 e2)⟩
      algebraMap_mem' := fun c φ => ⟨V.smul_mem c φ.2, map_smul T c φ⟩ }
  have hL : ∀ X, lie E a X ∈ S := fun X φ => ⟨hl X _ φ.2, hT X φ⟩
  have hΔ : lapOp E a ∈ S :=
    S.sum_mem fun τ _ => S.sum_mem fun i _ => S.sum_mem fun j _ => S.add_mem (S.pow_mem (hL _) 2) (S.pow_mem (hL _) 2)
  exact (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 hΔ)) (Polynomial.aeval_mem_adjoin_singleton ℂ _) φ
end GlobalTheory.KeepOrth
