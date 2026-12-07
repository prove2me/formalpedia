-- Prove2me | solution 1 for GlobalTheory.MovedSplitEq.globLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:12.992518+00:00
-- url     : https://prove2.me/submissions/e10be933-0533-46a4-ac22-4e824f197ea0

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_03.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VertexLatticeEqAtMulSplitSupported
import Theorems.hex_56.hex_6e.Thm_GlobalTheory_MovedSplitEq_conj_int
import Theorems.hex_ea.hex_d2.Thm_GlobalTheory_MovedSplitEq_supp_inv
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_MovedSplitEq_pow_mul_mem_intAf
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d3.hex_c6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ConjugateMinimaInstance_conj_int
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
    (hg : ((1 : E) ⊗ₜ[F] α : E ⊗[F] Formalism.L2.Herm.Af F) • (g.1 - 1) = g.1 - 1) :
    ∃ c : ℕ, ∀ x ∈ Formalism.UG.CS.globLat y Λ, ((p ^ c : ℕ) : 𝓞 E) • x ∈ Formalism.UG.CS.globLat (g * y) Λ := by
  obtain ⟨c, hc⟩ := conj_int (Formalism.L2.Herm.intAf F E) _ p (pow_mul_mem_intAf (E := E) v p hp α hα) (y * β) (g⁻¹).1
    (supp_inv _ g hg)
  refine ⟨c, fun x hx => ?_⟩
  set ι := Formalism.UG.inclE (F := F) (E := E) (Formalism.L2.Herm.Af F) with hι
  have hx1 := (hβ ((y⁻¹).1 *ᵥ fun i => ι (x i))).1 hx
  have e1 : ∀ z, (β⁻¹).1 *ᵥ ((y⁻¹).1 *ᵥ z) = ((y * β)⁻¹).1 *ᵥ z := fun z => by
    rw [Matrix.mulVec_mulVec, _root_.mul_inv_rev, Units.val_mul]
  rw [e1] at hx1
  have h2 := hc _ hx1
  refine (hβ (((g * y)⁻¹).1 *ᵥ fun i => ι ((((p ^ c : ℕ) : 𝓞 E) • x) i))).2 fun i => ?_
  have e2 : (fun i => ι ((((p ^ c : ℕ) : 𝓞 E) • x) i)) = ((p : E ⊗[F] Formalism.L2.Herm.Af F) ^ c) • fun i => ι (x i) := by
    funext k
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_mul, map_natCast, map_natCast, smul_eq_mul, Nat.cast_pow]
  rw [e2, Matrix.mulVec_smul, Matrix.mulVec_smul, _root_.mul_inv_rev g y, Units.val_mul, ← Matrix.mulVec_mulVec, e1,
    Pi.smul_apply, smul_eq_mul]
  exact h2 i
end GlobalTheory.MovedSplitEq
