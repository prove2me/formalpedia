-- Prove2me | solution 1 for UpperTheory.GalS.IsGalU.aw_locPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:34:26.011056+00:00
-- url     : https://prove2.me/submissions/9c44761a-629f-4b3b-9be8-5e6d057c9b0c

import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLanglandsGaloisCompat
import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_UnrRecOfHasSat
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CuspRep_ParLaws_isRec_locRec
import Theorems.hex_b7.hex_a7.Thm_GlobalTheory_CuspRep_ParLaws_locPar_mk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4c.hex_8b.Thm_UpperTheory_GalN_IsGalU_aw
import Theorems.hex_af.hex_05.Thm_UpperTheory_GalS_IsGalU_aw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.HeightCounting GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  {π : CuspSub E a} {χ : HChar (maximalRealSubfield E)} {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL (Fin a) (Qbar l)} {wt : ℤ}
  {HT : (E →+* Qbar l) → Multiset ℤ} {w : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
namespace UpperTheory.GalS
namespace IsGalU
theorem _root_.solution (hL : GlobalTheory.Published.LocalLanglandsGL) (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL)
    (H : IsGalU π χ ι r wt HT) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (h : IsPlaceOver A w) :
    Aw (wdOf h hl ι r) ((ParLaws.locPar hL (CG.mk π) h).lpTw ((1 - (a : ℝ)) / 2)) := by
  obtain ⟨σ, hσ, -⟩ := LocEx.exists_isLocComp hF E a π w
  rw [ParLaws.locPar_mk hL hσ h]
  exact H.aw hl (ParLaws.isRec_locRec hL h) hσ
end IsGalU
end UpperTheory.GalS
