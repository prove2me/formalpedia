-- Prove2me | solution 1 for GlobalTheory.ExportPin.Model.hkFR_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:11.772437+00:00
-- url     : https://prove2.me/submissions/75ebec3e-2413-4069-8633-56c4d2db472e

import Mathlib
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsIsHeckeSetting
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ZeroDegreeOfPinFor
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportPin GlobalTheory.ExportPin.Model
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (Rl : RealDat3 D A3 Ks) (cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd) (S : RatDat D.ntw) (Y : NExpRealS Rl cG S)
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.ExportPin.Model
theorem _root_.solution (i : D.ntw.Tw) (j : ℕ) (b : Bool) {f : ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)}
    (hs : HeckeStabR S j f) (k : ℕ) (P : PlE D.host) :
    (f k P = 0 → hkFR S i j b f hs k P = 0) ∧ (f k P = 1 → hkFR S i j b f hs k P = 1) := by
  constructor
  · intro h
    unfold hkFR
    have : ((f k P).restrictScalars S.Ks).restrict (p := (S.A j).WK) (q := (S.A j).WK) (fun x hx => hs k P x hx) = 0 := by
      ext x
      exact congrArg (fun t : Module.End D.what₂.LL (S.WL j) => t x) h
    rw [this]
    exact map_zero (Module.End.baseChangeHom S.Ks (KB S i b) (FmK S j))
  · intro h
    unfold hkFR
    have : ((f k P).restrictScalars S.Ks).restrict (p := (S.A j).WK) (q := (S.A j).WK) (fun x hx => hs k P x hx) = 1 := by
      ext x
      exact congrArg (fun t : Module.End D.what₂.LL (S.WL j) => t x) h
    rw [this]
    exact map_one (Module.End.baseChangeHom S.Ks (KB S i b) (FmK S j))
end GlobalTheory.ExportPin.Model
