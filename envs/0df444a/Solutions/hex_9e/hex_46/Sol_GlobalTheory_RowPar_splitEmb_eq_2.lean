-- Prove2me | solution 2 for GlobalTheory.RowPar.splitEmb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:58.881561+00:00
-- url     : https://prove2.me/submissions/f4f93221-92fb-467d-a24a-4db10f64a944

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetAutSelfNaut
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeAlgebraCompUnitaryGroupAntidiagTransportMemStatement
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIffStatement
import Definitions.hex_ae.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitarySatakeInvariantAntidiagTransportStatement
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertHeckeOperatorIndepOfInertDatumStatement
import Definitions.hex_b5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactorStatement
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_35.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtAdicCompletion
import Theorems.hex_8d.hex_73.Thm_GlobalTheory_RowPar_ringHom_ext_adicCompletion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.RowPar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocLanglands
namespace GlobalTheory.RowPar
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (w : HeightOneSpectrum (𝓞 L)) (si si' : L →ₐ[maximalRealSubfield L] v.adicCompletion (maximalRealSubfield L))
    (i i' : v.adicCompletion (maximalRealSubfield L) ≃+* w.adicCompletion L) (hi : Continuous i) (hi' : Continuous i')
    (hix : ∀ x, i (si x) = algebraMap L _ x) (hix' : ∀ x, i' (si' x) = algebraMap L _ x) : si' = si ∧ i' = i := by
  have e : (i' : v.adicCompletion (maximalRealSubfield L) →+* w.adicCompletion L) = i := by
    refine ringHom_ext_adicCompletion v _ _ hi' hi fun y => ?_
    have h1 := hix (algebraMap _ L y)
    have h2 := hix' (algebraMap _ L y)
    rw [AlgHom.commutes] at h1 h2
    exact h2.trans h1.symm
  have e' : i' = i := RingEquiv.ext fun x => congrArg (fun f : v.adicCompletion (maximalRealSubfield L) →+* w.adicCompletion L => f x) e
  refine ⟨AlgHom.ext fun x => i.injective ?_, e'⟩
  rw [hix, ← hix' x, e']
end GlobalTheory.RowPar
