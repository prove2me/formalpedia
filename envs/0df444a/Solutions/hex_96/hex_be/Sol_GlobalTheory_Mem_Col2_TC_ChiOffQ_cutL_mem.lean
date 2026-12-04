-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChiOffQ.cutL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:22:01.109657+00:00
-- url     : https://prove2.me/submissions/c040a8e3-44ae-4dcf-9e77-9d5a3cbb7566

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ
open Formalism.UG.P
variable {F : Type} {iF : Field F} [NumberField F] {E : Type} {iE : Field E} [NumberField E]
  {iA : Algebra F E} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix n n E) (l : List (HeightOneSpectrum (𝓞 F)))
    (x : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (hx : x ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F)) :
    cutL l x ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F) := by
  induction l with
  | nil => exact hx
  | cons v l ih => exact afsplitU_mem v σ J 1 _ (one_mem _) ih
end GlobalTheory.Mem.Col2.TC.ChiOffQ
