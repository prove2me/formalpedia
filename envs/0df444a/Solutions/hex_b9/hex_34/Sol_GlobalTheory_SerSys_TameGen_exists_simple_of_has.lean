-- Prove2me | solution 1 for GlobalTheory.SerSys.TameGen.exists_simple_of_has
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:31:52.638153+00:00
-- url     : https://prove2.me/submissions/d0b82fde-448b-4d4b-933c-daea6728345a

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_5c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChainStatement
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Theorems.hex_3d.hex_4a.Thm_GlobalTheory_SerSys_TameGen_exists_simple
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_GLp_Supp_repK_alg
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.TameGen
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp CategoryTheory
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.SerSys.TameGen
theorem _root_.solution (S : Sys g) {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) ℚ_[g]) V) (f : (ZMod g)[X]) (h : Has S π f) :
    ∃ (τ : FDRep ℂ (Gn g n)) (φ : τ →ₗ[ℂ] fixK1 π), Simple τ ∧ Function.Injective φ ∧
      (∀ x u, φ (τ.ρ x u) = repK π x (φ u)) ∧ Representation.asAlgebraHom τ.ρ (S.e n f) = 1 := by
  obtain ⟨v, hv, hne⟩ := h
  refine exists_simple (repK π) (S.e n f) (S.central n f) ((repK π).asAlgebraHom (S.e n f) ⟨v, hv⟩)
    (fun e => hne ?_) ?_
  · rw [← repK_alg π _ ⟨v, hv⟩, e]; rfl
  · rw [← Module.End.mul_apply, ← map_mul, S.idem]
end GlobalTheory.SerSys.TameGen
