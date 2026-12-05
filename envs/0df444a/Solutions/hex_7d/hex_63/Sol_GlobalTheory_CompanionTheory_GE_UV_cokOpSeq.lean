-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.UV.cokOpSeq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:25:42.061482+00:00
-- url     : https://prove2.me/submissions/28e98474-1bf6-43d9-9b87-ce6473c352f3

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_2f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequence
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_GE_UV_app_apply_eq_of_comp_eq
import Theorems.hex_68.hex_09.Thm_GlobalTheory_CompanionTheory_GE_UV_cokOps_comm
import Theorems.hex_6b.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_cokernel
import Theorems.hex_7a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_GE_UV___cokOps_6877a6bdbd8e
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV
theorem solution {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules}
    {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)} {d : ℕ} (hM : OpSeq (k + 1) M T d) :
    OpSeq k (cokSeq M T) (cokOps hM.comm) d := by
  exact {
    coherent e := by
      haveI := (hM.coherent e).1
      exact isCoherent_cokernel (T (Fin.last k) e) (hM.coherent (e + 1))
    comm := cokOps_comm hM.comm
    gen e he U := by
      haveI := (hM.coherent (e + 1)).1
      haveI := (hM.coherent (e + 1 + 1)).1
      rw [eq_top_iff]
      rintro y -
      obtain ⟨z, rfl⟩ := surjective_cokernel_π_app (T (Fin.last k) (e + 1)) U.2 y
      have hz : z ∈ Submodule.span Γ(X, U) (⋃ i, Set.range ((T i (e + 1)).app U)) := by
        rw [hM.gen (e + 1) (by omega) U]; trivial
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 hz
        induction i using Fin.lastCases with
        | last =>
          have h0 : T (Fin.last k) (e + 1) ≫ cokernel.π (T (Fin.last k) (e + 1)) = 0 :=
            cokernel.condition _
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, h0,
            Scheme.Modules.Hom.zero_app]
          exact Submodule.zero_mem _
        | cast i =>
          refine Submodule.subset_span (Set.mem_iUnion.2 ⟨i, (cokernel.π (T (Fin.last k) e)).app U x, ?_⟩)
          exact app_apply_eq_of_comp_eq (B := cokSeq M T e) (C := cokSeq M T (e + 1))
            (cokernel.π (T (Fin.last k) e)) (cokOps hM.comm i e) (T i.castSucc (e + 1))
            (cokernel.π (T (Fin.last k) (e + 1))) (π_cokOps hM.comm i e) U.1 x
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        rw [map_add]
        exact Submodule.add_mem _ ha hb
      | smul r a _ ha =>
        rw [Scheme.Modules.Hom.app_smul]
        exact Submodule.smul_mem _ _ ha }
