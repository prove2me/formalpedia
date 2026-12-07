-- Prove2me | solution 1 for UpperTheory.GalN.V.eq_of_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:21.106769+00:00
-- url     : https://prove2.me/submissions/15d9ea83-ea0c-48fb-899e-e4e3d4c07a42

import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepOfPolarizedPairOfHyps
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_1e.hex_66.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_UnrRecOfHasSat
import Definitions.hex_f6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecOfRecLiteral
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5a.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SphericalOfHasSat
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e3.hex_23.Thm_GlobalTheory_WeilDeligne_WD_charPol_natDegree
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_d7.hex_4c.Thm_GlobalTheory_WeilDeligne_WD_unr_eq_lpUnr
import Theorems.hex_c8.hex_cc.Thm_GlobalTheory_WeilDeligne_WD_unr_iff_ine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.GalN.V
theorem _root_.solution {x y : WD h} (hy : y.unr) (hp : ∀ g : ↥(Weil h), x.charPol g = y.charPol g) (hm : x.mono0) : x = y := by
  have hd : x.lpDim = y.lpDim := by rw [← WD.charPol_natDegree x 1, hp, WD.charPol_natDegree]
  have hx : x.unr := (WD.unr_iff_ine x).2 ⟨hm, fun σ hσ => by
    have := ((WD.unr_iff_ine y).1 hy).2 σ hσ
    rw [WD.inePol_of_mem_Ine _ hσ] at this ⊢
    rw [hp, this, hd]⟩
  rw [WD.unr_eq_lpUnr x hx, WD.unr_eq_lpUnr y hy, WD.frobEig, WD.frobEig, WD.eig, WD.eig, hp]
end UpperTheory.GalN.V
