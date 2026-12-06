-- Prove2me | solution 2 for GlobalTheory.TiedUnif.isMultiplicityInner_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:20.181391+00:00
-- url     : https://prove2.me/submissions/29048fda-ac23-417b-abcd-8fce23c5b98f

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_87.hex_3a.Thm_Formalism_IndefR_Mult_ipM_spec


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
theorem _root_.solution {T T' : MMap M} (h : ipM M μ 𝓕 T T' ≠ 0) : IsMultIP M μ 𝓕 T T' (ipM M μ 𝓕 T T') :=
  ipM_spec M μ 𝓕 T T' (by
    by_contra hn
    exact h (by rw [ipM, dif_neg hn]))
end GlobalTheory.TiedUnif
