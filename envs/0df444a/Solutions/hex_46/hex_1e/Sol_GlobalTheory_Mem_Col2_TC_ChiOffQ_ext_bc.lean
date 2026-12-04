-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChiOffQ.ext_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:22:05.91449+00:00
-- url     : https://prove2.me/submissions/80d7b859-b334-45b3-abdf-1cdd7a53cdcd

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
import Theorems.hex_c1.hex_a3.Thm_Formalism_UG_P_afsplit_inj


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
theorem _root_.solution (x y : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (h : ∀ w : HeightOneSpectrum (𝓞 F), bc (prV (E := E) w) x = bc (prV (E := E) w) y) : x = y := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [← sub_eq_zero]
  apply afsplit_inj
  intro w
  have e := congrArg (fun g : GL n (E ⊗[F] w.adicCompletion F) => g.val i j) (h w)
  change ((x : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)).map (prV (E := E) w)) i j =
    ((y : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)).map (prV (E := E) w)) i j at e
  rw [Matrix.map_apply, Matrix.map_apply] at e
  rw [map_sub, e, sub_self]
end GlobalTheory.Mem.Col2.TC.ChiOffQ
