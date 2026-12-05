-- Prove2me | solution 1 for GlobalTheory.T.heckeVec_satake_sum_unitaryBorel_representatives
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:49:44.978628+00:00
-- url     : https://prove2.me/submissions/1644ee5b-576f-495a-a563-06b2396561a3

import Mathlib
import Definitions.hex_9d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeVecSatakeSumUnitaryBorelRepresentatives
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_c2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeVecSatakeSumUnitaryBorelRepresentativesStatement
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_SatBorel_heckeVec_satU_borel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ), IsUnramInv ϖ σ q → ∀ (n : ℕ), ∀ h ∈ Hecke ℂ (KU σ n), ∃ (ι : Type) (_ : Fintype ι) (b : ι → GU σ n), (∀ i, IsBorelU (b i)) ∧ (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : Representation ℂ (GU σ n) M) (s : M), (∀ k ∈ KU σ n, π k s = s) → heckeVec π (KU σ n) h s = ∑ i, h (b i) • π (b i) s) ∧ ∀ α : Fin (n / 2) → ℂˣ, SatU ϖ q h (fun i => (α i : ℂ)) = ∑ i, h (b i) * ∏ k : Fin (n / 2), ((α k : ℂ) * (q : ℂ) ^ (-((n : ℤ) - 1 - 2 * (k.1 : ℤ)))) ^ ordL ((b i).1.1 (lo n k) (lo n k)) := by
  first | exact @GlobalTheory.SatBorel.heckeVec_satU_borel | exact GlobalTheory.SatBorel.heckeVec_satU_borel | (intros; apply GlobalTheory.SatBorel.heckeVec_satU_borel <;> assumption)
