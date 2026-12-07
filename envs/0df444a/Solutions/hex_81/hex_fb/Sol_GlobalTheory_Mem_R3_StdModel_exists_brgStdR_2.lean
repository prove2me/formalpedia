-- Prove2me | solution 2 for GlobalTheory.Mem.R3.StdModel.exists_brgStdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:38.430529+00:00
-- url     : https://prove2.me/submissions/a8ed63bb-e258-42ff-b5ff-eb1acea1b970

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
import Theorems.hex_d7.hex_a5.Thm_GlobalTheory_Mem_R3_StdModel_lamRdef_eq
import Theorems.hex_ba.hex_0f.Thm_GlobalTheory_Mem_R3_StdModel_exists_matEq
import Theorems.hex_49.hex_87.Thm_P2M_GlobalTheory_Mem_R3_StdModel_gram_X__d529427f44e7
import Theorems.hex_71.hex_7b.Thm_GlobalTheory_Mem_R3_StdModel_matEq_unique
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1e.hex_a2.Thm_GlobalTheory_CoefSpace_exists_coef_dualPair
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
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
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Indef
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.StdModel
theorem _root_.solution (hI : I.Ok) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (hβ : L.βX = 1) (θ : InfFam X.toD7) (hθ : IsInfFam θ)
    (M : DSModel X.toD7.sp.X' (parB (Ptw X.toD7) X.toD7.R.m)) :
    ∃ cX : CoefA X.toD7.sp.X', cX.Is ∧ ∃ jR, BrgStdR X I hX U Xg tr L cX jR := by
  obtain ⟨cX, pr, c0, gr, hIs, -, -, hT, -⟩ := GlobalTheory.CoefSpace.exists_coef_dualPair X.toD7 θ M hθ
  have hr : X.toD7.sp.X'.rank = X.B.R.N X.B.R.m - 1 := by rw [X.toD7.sp.X'_rank, rank_X'_eq]; rfl
  obtain ⟨c, hc, hli⟩ := transport (W := cX.W) (K := X.toD7.what₂.LL) (E := X.toD7.host.E) (ι' := X.toD7.what₂.Tau) X.toD7.what₂.embLL hr _
    X.B.wts.sgTrue (fun τ a a' e => lamRdef_eq X τ a a' e)
    (fun l => rhoV (labLL X.toD7) l) c0 hT.2.1 (Bridge.IsRatMat X.toD7.sp.X') (fun γ v => cX.coef.ρ γ v) hT.1
  choose x hx using exists_matEq (D := X.toD7) X.toD7.sp.X' hr (gram_X' X I hI)
  refine ⟨cX, hIs, fun t f h => c ((((mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).res
    (mtildeKOk _ _ _ _ hX)).symm f).1 (decoPt (F := X.toD7.host.F) (E := X.toD7.host.E) X.toD7.sp.cm (X.B.R.N X.B.R.m - 1) ∅ (rowSG (X.B.primes px) I.sel t.1) (QuotientGroup.mk (x h)))), ?_⟩
  unfold BrgStdR StdSide
  rw [hβ]
  refine ⟨c, hc, ?_, hli, X.toD7.sp.cm, fun h => ⟨x h, hx h⟩⟩
  intro hc' t φ h y hm
  obtain rfl : x h = y := Subtype.ext (matEq_unique (hx h) hm)
  exact congrArg (fun g : (mtildeKGSD (Pr := X.B.primes px) X.B.wts I.Ch I.sel t.1).EqFun => c (g.1 _))
    (LinearEquiv.symm_apply_apply _ φ.2)
end GlobalTheory.Mem.R3.StdModel
