-- Prove2me | solution 1 for GlobalTheory.NormSum.MovedTheta.mv_mem_IhE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:48:37.840388+00:00
-- url     : https://prove2.me/submissions/4420d1e7-e4c6-45d5-80c6-7c26cd73eb95

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Theorems.hex_6d.hex_4e.Thm_GlobalTheory_NormSum_MovedTheta_mv_zero
import Theorems.hex_7c.hex_a9.Thm_GlobalTheory_NormSum_MovedTheta_mv_add
import Theorems.hex_5d.hex_76.Thm_GlobalTheory_NormSum_MovedTheta_mv_smul
import Theorems.hex_c0.hex_af.Thm_GlobalTheory_NormSum_MovedTheta_inc_int
import Theorems.hex_e0.hex_6c.Thm_GlobalTheory_NormSum_MovedTheta_mv_int_of_hom
import Theorems.hex_5a.hex_eb.Thm_GlobalTheory_NormSum_MovedTheta_mul_mem_IhE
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedTheta
open Matrix GlobalTheory.NormSum.AdLattice
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.NormSum.MovedTheta
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {g : GL (Fin N) (AE D)} {g' : GL (Fin N') (AE D)}
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (h : Moves D g L) (h' : Moves D g' L') {c : 𝓞 D.host.K} (hc : c ∈ cc)
    {B : Matrix (Fin N') (Fin N) D.host.E} (hB : B ∈ YYl D L L') (i : Fin N') (j : Fin N) :
    mv g g' (((c : D.host.K) : D.host.E) • B) i j ∈ IhE D cc := by
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨a, ha, A, hA, rfl⟩ := hB
    rw [smul_smul, mv_smul]
    exact AddSubgroup.subset_closure ⟨c, hc, a, ha, _, mv_int_of_hom h h' hA i j, rfl⟩
  | zero => rw [smul_zero, mv_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [smul_add, mv_add]; exact add_mem hu hv
  | smul o u _ hu =>
    have e : o • u = (o : D.host.E) • u := rfl
    rw [e, smul_comm, mv_smul]
    exact mul_mem_IhE (inc_int o) hu
end GlobalTheory.NormSum.MovedTheta
