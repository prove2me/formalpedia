-- Prove2me | solution 1 for GlobalTheory.SemilinTransport.semi_grp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:17.465519+00:00
-- url     : https://prove2.me/submissions/9b8ddf2a-7324-4dea-b98f-7a826a33a2c5

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_3f.hex_b8.Thm_GlobalTheory_SemilinTransport_grp_tprod
import Theorems.hex_01.hex_69.Thm_GlobalTheory_SemilinTransport_onFactor_rep
import Theorems.hex_34.hex_49.Thm_GlobalTheory_SemilinTransport_semi_smul
import Theorems.hex_08.hex_5c.Thm_GlobalTheory_SemilinTransport_semi_tprod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemilinTransport
open MvPolynomial
variable {R : Type} [CommRing R] {ι : Type} (N : ℕ) (mu : ι → ℕ → ℕ)
theorem solution [DecidableEq ι] (g : R ≃+* R) (h : ι → GL (Fin N) R)
    (hh : ∀ τ a b, g ((h τ : Matrix (Fin N) (Fin N) R) a b) = (h τ : Matrix (Fin N) (Fin N) R) a b)
    (y : NablaT R N mu) :
    semi N mu (g : R →+* R) (grp R N mu h y) = grp R N mu h (semi N mu (g : R →+* R) y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, semi_smul, semi_smul, map_smul, grp_tprod, semi_tprod, semi_tprod, grp_tprod]
    congr 2
    funext τ
    exact onFactor_rep N g (h τ) (hh τ) _ (x τ)
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
