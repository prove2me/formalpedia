-- Prove2me | solution 2 for GlobalTheory.Mem.R3.StdModel.exists_brgStdV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:28.224274+00:00
-- url     : https://prove2.me/submissions/dee23205-b4a4-4fff-9680-d333c9974253

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Theorems.hex_51.hex_34.Thm_GlobalTheory_Mem_R3_StdModel_transport
import Theorems.hex_ba.hex_0f.Thm_GlobalTheory_Mem_R3_StdModel_exists_matEq
import Theorems.hex_ed.hex_e3.Thm_GlobalTheory_Mem_R3_StdModel_lamLdef_eq
import Theorems.hex_20.hex_b4.Thm_GlobalTheory_Mem_R3_StdModel_gram_V
import Theorems.hex_71.hex_7b.Thm_GlobalTheory_Mem_R3_StdModel_matEq_unique
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dc.hex_38.Thm_GlobalTheory_CoefModel_exists_coef_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_cd.hex_65.Thm_GlobalTheory_Mem_Pre_V_posDef
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.StdModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc X.B px → X.B.LL))
  (tr : TrI X.B px)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.StdModel
theorem _root_.solution (hI : I.Ok) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (i : Fin X.toD7.R.m) (hβ : L.βV i = 1) :
    ∃ cV : CoefA (Vc X.toD7 i), cV.Is ∧ ∃ jL, BrgStdV X I hX U Xg tr L i cV jL := by
  obtain ⟨cV, c0, hIs, hT, -⟩ := GlobalTheory.CoefModel.exists_coef_lift X.toD7 i (X.B.V_posDef _ (by omega) i.2)
  have hr : (Vc X.toD7 i).rank = X.B.R.nV := X.toD7.sp.V_rank _ (by omega) i.2
  obtain ⟨c, hc, hli⟩ := transport (W := cV.W) (K := X.toD7.what₂.LL) (E := X.toD7.host.E) (ι' := X.toD7.what₂.Tau) X.toD7.what₂.embLL hr _
    (X.B.wts.lamV ((i : ℕ) + 1)) (fun τ a a' e => lamLdef_eq X ((i : ℕ) + 1) (by omega) i.2 τ a a' e)
    (fun l => rhoVr (labLL X.toD7) l) c0 hT.2.1 (Bridge.IsRatMat (Vc X.toD7 i)) (fun γ v => cV.coef.ρ γ v) hT.1
  choose x hx using exists_matEq (D := X.toD7) (Vc X.toD7 i) hr (gram_V X I hI i)
  refine ⟨cV, hIs, fun t f h => c ((((mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).res
    (mtKOk _ _ _ _ hX _)).symm f).1 (decoPt (F := X.toD7.host.F) (E := X.toD7.host.E) X.toD7.sp.cm X.B.R.nV ∅ (rowSG (X.B.primes px) I.sel t.1) (QuotientGroup.mk (x h)))), ?_⟩
  unfold BrgStdV StdSide
  rw [hβ]
  refine ⟨c, hc, ?_, hli, X.toD7.sp.cm, fun h => ⟨x h, hx h⟩⟩
  intro hc' t φ h y hm
  obtain rfl : x h = y := Subtype.ext (matEq_unique (hx h) hm)
  exact congrArg (fun g : (mtKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1 ((i : ℕ) + 1)).EqFun => c (g.1 _))
    (LinearEquiv.symm_apply_apply _ φ.2)
end GlobalTheory.Mem.R3.StdModel
