-- Prove2me | solution 2 for GlobalTheory.TiedUnif.eq_of_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:27:23.612493+00:00
-- url     : https://prove2.me/submissions/a1ce04e2-c87f-4172-997c-245956d51fef

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_37.hex_eb.Thm_GlobalTheory_TiedUnif_prod_inner_self
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_TiedUnif_eq_smul_of_eval_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (H : HMod (MMap M)) (d : ℂ) (h : ∀ x y : H.H, inner ℂ x y = d * ipM M μ 𝓕 (H.e x) (H.e y))
    {v : M.Vec} (hv : IsUnitV v) {x y : H.H} (hxy : H.e x v = H.e y v) : x = y := by
  have := (eq_smul_of_eval_eq H d h hv hv hxy).1
  rwa [prod_inner_self hv, one_smul] at this
end GlobalTheory.TiedUnif
