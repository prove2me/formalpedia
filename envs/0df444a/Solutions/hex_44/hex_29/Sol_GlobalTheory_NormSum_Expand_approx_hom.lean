-- Prove2me | solution 1 for GlobalTheory.NormSum.Expand.approx_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:41:22.730452+00:00
-- url     : https://prove2.me/submissions/092e2b9f-45ab-443b-9556-c6de4c2c075d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Theorems.hex_af.hex_59.Thm_GlobalTheory_NormSum_Expand_denom_fin
import Theorems.hex_7d.hex_dc.Thm_GlobalTheory_NormSum_Expand_approx
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_NormSum_Expand_conj_int
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}
namespace GlobalTheory.NormSum.Expand
theorem _root_.solution {N N' : ℕ} (g : GL (Fin N) (AE D)) (g' : GL (Fin N') (AE D)) {L L'}
    (hL : Moves D g L) (hL' : Moves D g' L') (A : Matrix (Fin N') (Fin N) D.host.E)
    (hA : ∀ i j, inc D (A i j) ∈ OhE D) (M : ℕ) (hM : 0 < M) :
    ∃ A' ∈ homL D L L', ∀ i j, ∃ w ∈ OhE D, dif g g' A A' i j = (M : AE D) * w := by
  obtain ⟨n, hn, h⟩ := denom_fin (fun k : Fin N × Fin N => (g : Matrix (Fin N) (Fin N) (AE D)) k.1 k.2)
  obtain ⟨n', hn', h'⟩ := denom_fin (fun k : Fin N' × Fin N' =>
    ((g'⁻¹ : GL (Fin N') (AE D)) : Matrix (Fin N') (Fin N') (AE D)) k.1 k.2)
  choose e w hw he using fun (i : Fin N') (j : Fin N) => approx (((g' : Matrix (Fin N') (Fin N') (AE D)) * A.map (inc D) *
      ((g⁻¹ : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D))) i j) (M * (n' * n)) (by positivity)
  refine ⟨Matrix.of e, Submodule.subset_span ?_, fun i j => ⟨((n' * n : ℕ) : AE D) * w i j,
    mul_mem (natCast_mem _ _) (hw i j), ?_⟩⟩
  · intro x hx
    have hx' := (hL x).1 hx
    rw [hL']
    have h1 : (fun j => inc D ((Matrix.of e).mulVec x j)) =
        ((Matrix.of e).map (inc D)).mulVec (fun j => inc D (x j)) := by
      funext i
      exact RingHom.map_mulVec (inc D) (Matrix.of e) x i
    rw [h1]
    exact conj_int (OhE D) g g' (A.map (inc D)) _ (Matrix.of w) M n n' (fun i j => h (i, j))
      (fun i j => h' (i, j)) hA hw he _ hx'
  · have := he i j
    rw [dif, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, this, Nat.cast_mul, mul_assoc]
end GlobalTheory.NormSum.Expand
