-- Prove2me | solution 1 for GlobalTheory.MovedSplitEq.globLat_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:08.765764+00:00
-- url     : https://prove2.me/submissions/cc865a31-5c9a-4cc0-a807-814e5262625e

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_ea.hex_d2.Thm_GlobalTheory_MovedSplitEq_supp_inv
import Theorems.hex_b1.hex_53.Thm_GlobalTheory_MovedSplitEq_globLat_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedSplitEq
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.MovedSplitEq
theorem _root_.solution {n : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E)) (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hβ : IsFrame β Λ)
    (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : (p : 𝓞 F) ∈ v.asIdeal) (α : FiniteAdeleRing (𝓞 F) F)
    (hα : ∀ w, w ≠ v → evalV F w α = 0) (g y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (hg : ((1 : E) ⊗ₜ[F] α : E ⊗[F] Formalism.L2.Herm.Af F) • (g.1 - 1) = g.1 - 1) (f : (Fin n → E) →ₗ[𝓞 E] (Fin n → E)) :
    ∃ c : ℕ, (∀ x ∈ (Formalism.UG.CS.globLat (g * y) Λ).comap f, ((p ^ c : ℕ) : 𝓞 E) • x ∈ (Formalism.UG.CS.globLat y Λ).comap f) ∧
      ∀ x ∈ (Formalism.UG.CS.globLat y Λ).comap f, ((p ^ c : ℕ) : 𝓞 E) • x ∈ (Formalism.UG.CS.globLat (g * y) Λ).comap f := by
  obtain ⟨c, hc⟩ := globLat_le Λ β hβ v p hp α hα g y hg
  obtain ⟨d, hd⟩ := globLat_le Λ β hβ v p hp α hα g⁻¹ (g * y) (supp_inv _ _ hg)
  rw [inv_mul_cancel_left] at hd
  refine ⟨c + d, fun x hx => ?_, fun x hx => ?_⟩
  · rw [pow_add, Nat.cast_mul, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap] at hx ⊢
    rw [map_smul]
    exact hd _ hx
  · rw [add_comm, pow_add, Nat.cast_mul, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap] at hx ⊢
    rw [map_smul]
    exact hc _ hx
end GlobalTheory.MovedSplitEq
