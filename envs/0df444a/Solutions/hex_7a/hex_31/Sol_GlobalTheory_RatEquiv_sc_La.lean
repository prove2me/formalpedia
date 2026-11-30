-- Prove2me | solution 1 for GlobalTheory.RatEquiv.sc_La
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:24.197266+00:00
-- url     : https://prove2.me/submissions/f473e445-58b4-4633-bee3-404d398329b0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_98.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisFamily
import Theorems.hex_2f.hex_7e.Thm_GlobalTheory_RatEquiv_sc_emb
import Theorems.hex_d5.hex_6d.Thm_GlobalTheory_RatEquiv_sc_symm_emb
import Theorems.hex_28.hex_11.Thm_GlobalTheory_RatEquiv_closure_iff
import Theorems.hex_9f.hex_38.Thm_GlobalTheory_RatEquiv_yy_smul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RatEquiv
variable {D : D7}
variable {N N' : ℕ} {s : D.host.E} (hs : s * D.host.conj s = 1) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)
namespace GlobalTheory.RatEquiv
theorem _root_.solution {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {d d' : D.host.E}
    (hd : d * D.host.conj d = 1) (hd' : d' * D.host.conj d' = 1) (hsd : s = d' * D.host.conj d)
    (h : ∀ x, x ∈ L ↔ d • x ∈ L₁) (h' : ∀ x, x ∈ L' ↔ d' • x ∈ L₁') (x : VC D N N') :
    sc N N' s hs x ∈ La D (tor0 D cc δ) L₁ L₁' ↔ x ∈ La D (tor0 D cc δ) L L' := by
  refine closure_iff _ ?_ ?_ x
  · rintro _ ⟨w, hw, A, hA, rfl⟩
    refine AddSubgroup.subset_closure ⟨w, hw, _, ?_, sc_emb hs cc δ w _⟩
    rw [hsd]
    refine yy_smul (fun x hx => (h _).2 ?_) (fun x hx => (h' x).1 hx) hA
    rwa [smul_smul, hd, one_smul]
  · rintro _ ⟨w, hw, A, hA, rfl⟩
    refine AddSubgroup.subset_closure ⟨w, hw, _, ?_, sc_symm_emb hs cc δ w _⟩
    rw [hsd, map_mul, VacMove.conj_conj]
    refine yy_smul (fun x hx => (h x).1 hx) (fun x hx => (h' _).2 ?_) hA
    rwa [smul_smul, hd', one_smul]
end GlobalTheory.RatEquiv
