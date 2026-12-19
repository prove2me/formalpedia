-- Prove2me | solution 1 for UpperTheory.V.Af.Smo.smo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:36:26.512697+00:00
-- url     : https://prove2.me/submissions/2471bc1f-24af-4077-a5da-d02e8f8d3f79

import Mathlib
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Smo
namespace UpperTheory.V.Af.Smo
theorem _root_.solution (h0 : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
      ∃ χ, Cen (π.twist χ))
    (h1 : TwistRed) (h2 : CenSame) (h3 : Pair) (h4 : InnerZero) (h5 : OrthTr) (h6 : OrthConv) :
    Published.StrongMultOneReal := by
  intro E _ _ _ n hn π π' hs
  obtain ⟨χ, hc⟩ := h0 E n hn π
  refine (h1 E n π π' χ).2 ?_
  have hs' := (h1 E n π π' χ).1 hs
  generalize π.twist χ = π at hc hs'
  generalize π'.twist χ = π' at hs'
  have hc' := h2 E n π π' hs' hc
  by_contra hi
  obtain ⟨φ, hφ, φ', hφ', β, β', e, h⟩ := h3 E n hn π π' hc hc' hs'
  let μ : Measure (Reduction.normOneGL E n) := Measure.haar
  rw [← Fb.map_carrier] at hφ hφ'
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  obtain ⟨ψ', hψ', rfl⟩ := hφ'
  have l := Fb.carrier_le_central π hc
  have l' := Fb.carrier_le_central π' hc'
  exact h (h6 E n μ ψ ψ' (l hψ) (l' hψ') (h5 E n μ _ _ l l' (Fb.stab_carrier π) (Fb.stab_carrier π')
    (h4 E n μ π π' hc hc' hi) ψ hψ ψ' hψ') β β' e)
end UpperTheory.V.Af.Smo
