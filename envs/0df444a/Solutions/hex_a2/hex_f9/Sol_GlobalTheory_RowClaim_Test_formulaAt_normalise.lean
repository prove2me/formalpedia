-- Prove2me | solution 1 for GlobalTheory.RowClaim.Test.formulaAt_normalise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:50:54.28251+00:00
-- url     : https://prove2.me/submissions/ee6c7a9f-eaf2-4185-9813-eebae29ba436

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.Test
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A} {large₂ : SizeData₂ D}
variable {ch : Choice R} {κ κ' : ℂ} {ze ze' : T → D.what₂.LL}
set_option maxHeartbeats 1600000
namespace GlobalTheory.RowClaim.Test
theorem _root_.solution (h : FormulaAt ch κ ze) :
    FormulaAt ch ((D.what₂.embLL (ze A.μ0))⁻¹ * κ) (fun t => (ze A.μ0)⁻¹ * ze t) ∧ (ze A.μ0)⁻¹ * ze A.μ0 = 1 := by
  obtain ⟨n, hn, e⟩ := h.1 A.μ0
  have hz : ze A.μ0 ≠ 0 := fun z => by
    rw [z, zero_pow hn.ne'] at e
    exact zero_ne_one e
  refine ⟨⟨fun t => ?_, fun t x hx a => ?_⟩, inv_mul_cancel₀ hz⟩
  · obtain ⟨k, hk, e'⟩ := h.1 t
    refine ⟨n * k, mul_pos hn hk, ?_⟩
    rw [mul_pow, inv_pow, pow_mul, e, one_pow, inv_one, one_mul, mul_comm, pow_mul, e', one_pow]
  · have := h.2 t x hx a
    rw [map_mul, map_inv₀, mul_assoc _ κ, ← this]
    ring
end GlobalTheory.RowClaim.Test
