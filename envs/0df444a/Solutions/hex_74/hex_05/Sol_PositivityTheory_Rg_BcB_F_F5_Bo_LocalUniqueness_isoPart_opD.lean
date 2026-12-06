-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness.isoPart_opD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:30:44.474655+00:00
-- url     : https://prove2.me/submissions/85952fbb-302e-429e-bbed-fc8e02317cbd

import Definitions.hex_32.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FinDiscNOf
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_be.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_LocUniq
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ce.hex_4a.Thm_GlobalTheory_CuspRep_LocUniq_isoPart_comm
import Theorems.hex_18.hex_38.Thm_GlobalTheory_CuspRep_LocUniq_isoPart_fin
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.DiscLocEx
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.F5.Bo PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness
theorem _root_.solution {V : Submodule ℂ (Sm E a)} (hV : IsStable V) (w : HeightOneSpectrum (𝓞 E)) {W : Type}
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin a) (w.adicCompletion E)) W) (o : Op E a) {x : V}
    (hx : x ∈ GlobalTheory.CuspRep.LocUniq.isoPart σ (locRepD hV w)) :
    opD hV o x ∈ GlobalTheory.CuspRep.LocUniq.isoPart σ (locRepD hV w) := by
  cases o with
  | fin k =>
    exact GlobalTheory.CuspRep.LocUniq.isoPart_fin (finPartD hV) w σ k hx
  | cpt k =>
    refine GlobalTheory.CuspRep.LocUniq.isoPart_comm σ _ _ (fun g y => Subtype.ext ?_) hx
    change (rt E a (infGL E a (Unitary.toUnits k)) * rt E a (finGL E a (locGL E a w g))) y.1 =
      (rt E a (finGL E a (locGL E a w g)) * rt E a (infGL E a (Unitary.toUnits k))) y.1
    rw [← map_mul, ← map_mul, infGL_comm]
  | lie X =>
    refine GlobalTheory.CuspRep.LocUniq.isoPart_comm σ _ _ (fun g y => Subtype.ext ?_) hx
    exact LinearMap.congr_fun (lie_rt_fin X (locGL E a w g)) y.1
end PositivityTheory.Rg.BcB.F.F5.Bo.LocalUniqueness
