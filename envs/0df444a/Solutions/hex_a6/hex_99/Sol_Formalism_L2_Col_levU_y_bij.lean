-- Prove2me | solution 1 for Formalism.L2.Col.levU_y_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:10.625624+00:00
-- url     : https://prove2.me/submissions/1c38e3c8-555c-4f28-a232-3e6936bda963

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_ab.hex_7f.Thm_Formalism_L2_Col_adToCls_injective
import Theorems.hex_8a.hex_1c.Thm_Formalism_L2_Col_adToCls_adClsOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (s : DecoCl n ST SG H → DecoSet E n ST SG)
    (hs : ∀ c, decoCls n ST SG H (s c) = c) :
    Function.Bijective (fun c : DecoCl n ST SG H =>
      (Quotient.mk'' (ptOf hc n ST SG (s c)) : Formalism.UG.ClassSet
        ((Formalism.UG.ratPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F)).subgroupOf
          (Formalism.UG.UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F)))
        ((levU hc n ST SG H).subgroupOf (Formalism.UG.UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F))))) := by
  have hinv : ∀ c, adToCls hc n ST SG H (adClsOf hc n ST SG H (s c)) = c := fun c => by
    rw [adToCls_adClsOf hc n ST SG H hS, hs]
  constructor
  · intro c c' h
    have h' : adClsOf hc n ST SG H (s c) = adClsOf hc n ST SG H (s c') := h
    rw [← hinv c, ← hinv c', h']
  · intro q
    refine ⟨adToCls hc n ST SG H q, ?_⟩
    exact adToCls_injective hc n ST SG H (hinv _)
end Formalism.L2.Col
