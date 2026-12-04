-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.charPol_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:27:28.650609+00:00
-- url     : https://prove2.me/submissions/b23e08dc-d586-477a-85d7-37af1800143c

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_Pst_IsModel_enlarge
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_Pst_wdAt_of_isPstAt
import Theorems.hex_8e.hex_90.Thm_GlobalTheory_T_charpoly_weilDeligne_potSemistable_enlarge_coefficients
import Theorems.hex_ca.hex_75.Thm_GlobalTheory_T_isPotentiallySemistable_coefficientField_enlarge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution {n : ℕ} {r : ↥(Dec (F := E) A) →* GL (Fin n) (Om l)} {r₂ : ↥(Dec (F := E) A) →* GL (Fin n) ↥LL.1}
    (hm₂ : IsModel Bw r LL r₂) (hV₂ : IsPst P (Bw.repE LL r₂)) (σ : ↥(Weil h)) :
    (wdAt P ι Bw h hj r).charPol σ = (wdPst P ι Bw h hj (Bw.repE LL r₂)).charPol σ := by
  obtain ⟨L₁, r₁, hm₁, hV₁, e₁⟩ := wdAt_of_isPstAt ι Bw h hj (r := r) ⟨LL, r₂, hm₂, hV₂⟩
  have h₁ : L₁.1 ≤ (supExt L₁ LL).1 := le_sup_left
  have h₂ : LL.1 ≤ (supExt L₁ LL).1 := le_sup_right
  have e := IsModel.unique Bw r (hm₁.enlarge h₁) (hm₂.enlarge h₂)
  rw [e₁, ← GlobalTheory.T.charpoly_weilDeligne_potSemistable_enlarge_coefficients P ι Bw h hj h₁ r₁ hV₁ (GlobalTheory.T.isPotentiallySemistable_coefficientField_enlarge P Bw h₁ r₁ hV₁),
    ← GlobalTheory.T.charpoly_weilDeligne_potSemistable_enlarge_coefficients P ι Bw h hj h₂ r₂ hV₂ (GlobalTheory.T.isPotentiallySemistable_coefficientField_enlarge P Bw h₂ r₂ hV₂), e]
end UpperTheory.V.Loc.PstExact
