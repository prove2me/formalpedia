-- Prove2me | solution 1 for Formalism.L2.DIV.mkAct_injective
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:09:43.447127+00:00
-- url     : https://prove2.me/submissions/181bc54f-2646-4234-8ffb-20ca529e4490

import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Mathlib.Tactic
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open Formalism Formalism.L2 Formalism.L2.DIV
open scoped TensorProduct
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin n → E)) (hΛ : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) :
    Function.Injective (mkAct Λ)  := by
  intro g h e
  apply Subtype.ext
  apply Units.ext
  have key : ∀ v ∈ Submodule.span E (Λ : Set (Fin n → E)),
      ((g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ v = ((h : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      have := congrArg Subtype.val (LinearMap.congr_fun e ⟨x, hx⟩)
      exact this
    | zero => rw [mulVec_zero, mulVec_zero]
    | add x y _ _ hx hy => rw [mulVec_add, mulVec_add, hx, hy]
    | smul c x _ hx => rw [mulVec_smul, mulVec_smul, hx]
  apply Matrix.toLin'.injective
  refine LinearMap.ext (fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact key v (by rw [hΛ]; exact Submodule.mem_top)

