-- Prove2me | solution 1 for GlobalTheory.AV.KerPart.finrank_quot_kerIdeal_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:17.905161+00:00
-- url     : https://prove2.me/submissions/4d7a8bf0-6000-425a-a3ac-573215316df8

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
import Theorems.hex_64.hex_06.Thm_GlobalTheory_PDiv_finrank_eq_ker_mul_range
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_finrank_baseChange
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.AV GlobalTheory.AV.AbVar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.KerPart
variable {k : Type} [Field k] {A B : AbVar k}
namespace GlobalTheory.AV.KerPart
theorem _root_.solution {p : ℕ} {G H : PDivGroup p k} (φ : G ⟶ H) (n : ℕ) :
    Module.finrank k (G.A n ⧸ kerIdeal (φ.app n)) ∣ p ^ (n * G.height) := by
  have h := finrank_eq_ker_mul_range k (G.A n) (H.A n) (φ.app n)
  have h2 : Module.finrank k (G.A n) = p ^ (n * G.height) := by
    have h3 := G.fibreDim_eq n ⟨⊥, Ideal.isPrime_bot⟩
    rw [fibreDim, Module.finrank_baseChange] at h3
    exact h3
  exact ⟨_, h2 ▸ h⟩
end GlobalTheory.AV.KerPart
