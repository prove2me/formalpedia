-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChiOffQ.glAdeleReplaceComponentByOne_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:44.915613+00:00
-- url     : https://prove2.me/submissions/ed0d20f8-ba0d-4703-8cb7-4a764122cb7a

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
import Theorems.hex_9e.hex_2c.Thm_Formalism_UG_P_afsplitC_prV_ne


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
open Classical
namespace GlobalTheory.Mem.Col2.TC.ChiOffQ
theorem _root_.solution (v w : HeightOneSpectrum (𝓞 F)) (x : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    bc (prV (E := E) w) (cut1 v x) = if w = v then 1 else bc (prV (E := E) w) x := by
  by_cases h : w = v
  · subst h; rw [if_pos rfl]
    change bc (prV (E := E) w) (afsplitU w 1 x) = 1
    exact afsplit_right1 w 1 x
  · rw [if_neg h]
    apply Units.ext
    rw [afsplit_coe_bc_prV, afsplit_coe_bc_prV]
    exact afsplitC_prV_ne v w h _ _
end GlobalTheory.Mem.Col2.TC.ChiOffQ
