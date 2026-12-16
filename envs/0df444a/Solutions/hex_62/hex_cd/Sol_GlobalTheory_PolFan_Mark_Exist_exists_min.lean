-- Prove2me | solution 1 for GlobalTheory.PolFan.Mark.Exist.exists_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:30:55.117983+00:00
-- url     : https://prove2.me/submissions/536eaca9-ac05-47aa-b77d-95ebd8ac174e

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_f7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealCone
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCell
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Definitions.hex_24.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BilinFormExistsPrimitiveOfNeZero
import Definitions.hex_9f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureSumIndecomposableFaceOfAdditiveStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Theorems.hex_fc.hex_2c.Thm_GlobalTheory_PolFan_Mark_Exist_cone_nonneg
import Theorems.hex_16.hex_2b.Thm_GlobalTheory_PolFan_Mark_Exist_cone_bal
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.Mark
open GlobalTheory.PolFan.Mark.Exist
variable {O : Type} [CommRing O] {bar : O → O} {q : ℕ} {ψ lab : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X]
namespace GlobalTheory.PolFan.Mark.Exist
theorem _root_.solution (hl : IsCarrierDim bar q ψ lab) (hX : Module.finrank O X ≤ q) {m : ℕ}
    {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCell bar ψ γ) {x : LinearMap.BilinForm ℤ X} (hx : InRCone γ x) :
    ∃ (n : ℕ) (τ : Fin n → LinearMap.BilinForm ℤ X), IsCell bar ψ τ ∧ InRCone τ x ∧ (genRank τ : ℝ) = lab.evalZ x := by
  have hS : {k : ℕ | ∃ (n : ℕ) (τ : Fin n → LinearMap.BilinForm ℤ X), IsCell bar ψ τ ∧ InRCone τ x ∧
      genRank τ = k}.Nonempty := ⟨genRank γ, ⟨m, γ, hγ, hx, rfl⟩⟩
  obtain ⟨n, τ, hτ, hxτ, hr⟩ := Nat.sInf_mem hS
  refine ⟨n, τ, hτ, hxτ, ?_⟩
  rw [hl X hX x (cone_bal hγ.mem hx) (cone_nonneg hγ.nonneg hx)]
  exact_mod_cast hr
end GlobalTheory.PolFan.Mark.Exist
