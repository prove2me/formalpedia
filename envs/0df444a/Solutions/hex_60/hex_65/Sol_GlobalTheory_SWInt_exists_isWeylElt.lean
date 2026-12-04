-- Prove2me | solution 1 for GlobalTheory.SWInt.exists_isWeylElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:48.663702+00:00
-- url     : https://prove2.me/submissions/d52382ce-9ba0-41ce-9f79-4fb2f8f5b10d

import Mathlib
import Definitions.hex_61.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRangeOfSteps
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
import Theorems.hex_47.hex_51.Thm_GlobalTheory_SWLit_WittModel_exists_weyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ}
variable {T : GL (Fin (n + n)) E} {w w' : UA σ J₂}
omit [NumberField E]
namespace GlobalTheory.SWInt
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {J : Matrix (Fin n) (Fin n) E} {l : E} (hl : l ≠ 0)
    (hJ : ∀ i j, σ ((l⁻¹ • J) j i) = -(l⁻¹ • J) i j) (h₂ : J₂ = dblGram finSumFinEquiv J) (hT : IsWittBasis σ J l T) :
    ∃ w ∈ ratU σ J₂, IsWeylElt σ T w := WittModel.exists_weyl hσ hl hJ h₂ hT
end GlobalTheory.SWInt
