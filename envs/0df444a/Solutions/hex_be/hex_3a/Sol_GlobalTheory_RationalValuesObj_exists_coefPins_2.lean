-- Prove2me | solution 2 for GlobalTheory.RationalValuesObj.exists_coefPins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:25.598632+00:00
-- url     : https://prove2.me/submissions/9143901a-39c8-46c2-a87a-138dc32fc72e

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Theorems.hex_60.hex_11.Thm_GlobalTheory_Mem_PlaceVal_exists_ext_VV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues (IsCoefExt RationalValues RationalValuesAt ValuesIn)
open GlobalTheory.Proof.PlaceExtensionValues
open GlobalTheory GlobalTheory.RationalValuesObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.RationalValuesObj
theorem _root_.solution (hF : R.fam_tie) (i : Fin D.R.m) {K' : Type} [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ)
    (hσ : σ'.comp jL = D.what₂.embLL) : ∃ c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W, CoefPins R i jL σ' c' := by
  obtain ⟨gramR, c0R, c0L, hT⟩ := hF
  obtain ⟨c', hc⟩ := GlobalTheory.Mem.PlaceVal.exists_ext_VV (W := (R.cV i).W) jL σ' hσ (FWT.lamV D i) (c0L i)
  exact ⟨c', hσ, gramR, c0R, c0L, hT, hc⟩
end GlobalTheory.RationalValuesObj
