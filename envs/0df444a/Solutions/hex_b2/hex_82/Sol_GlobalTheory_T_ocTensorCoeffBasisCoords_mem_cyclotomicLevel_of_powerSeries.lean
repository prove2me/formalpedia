-- Prove2me | solution 1 for GlobalTheory.T.ocTensorCoeffBasisCoords_mem_cyclotomicLevel_of_powerSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:03:00.764633+00:00
-- url     : https://prove2.me/submissions/7542006f-45f2-4319-92ec-5174016e2f13

import Mathlib
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPowe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPoweStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_07.hex_e3.Thm_GlobalTheory_Cyc_Decomp_Coord_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.Decomp TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (m n f : ℕ) [NeZero n] (o : Module.Basis (Fin f) ℤ_[l] ↥(OL LL)) (φ : LetA ↥(OL LL) n →+* OCO LL) (c : OC l), (∀ a : ↥(OL LL), φ (algebraMap ↥(OL LL) (LetA ↥(OL LL) n) a) = (1 : OC l) ⊗ₜ[ℤ_[l]] a) → φ letπ = c ⊗ₜ[ℤ_[l]] (1 : ↥(OL LL)) → ‖(c : PadicComplex l)‖ < 1 → (c : PadicComplex l) ∈ inC (Ks K m) → (∀ i k, kap o (φ (letE i)) k ∈ inC (Ks K m)) → ∀ a k, kap o (φ a) k ∈ intC (Ks K m) := by
  first | exact @GlobalTheory.Cyc.Decomp.Coord.coord | exact GlobalTheory.Cyc.Decomp.Coord.coord | (intros; apply GlobalTheory.Cyc.Decomp.Coord.coord <;> assumption)
end _root_.GlobalTheory.T
