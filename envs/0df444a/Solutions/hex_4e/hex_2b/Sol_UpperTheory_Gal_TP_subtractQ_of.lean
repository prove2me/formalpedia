-- Prove2me | solution 1 for UpperTheory.Gal.TP.subtractQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:20:07.390702+00:00
-- url     : https://prove2.me/submissions/44c02dee-7314-46ac-ba0b-37ae9839dbcb

import Mathlib
import Definitions.hex_e5.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_AllCoreOf
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DenseSplitFrobInvAway
import Definitions.hex_3a.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CoreAtQIffRowQ
import Theorems.hex_f1.hex_9f.Thm_UpperTheory_Gal_TP_weakIsoQ
import Theorems.hex_b2.hex_c8.Thm_UpperTheory_Gal_TP_atPlaceQ
import Theorems.hex_b5.hex_54.Thm_UpperTheory_Gal_TP_coreAtQ_iff_rowQ
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a7.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_nonempty
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_73.hex_c3.Thm_Formalism_HermitianLattices_Ext_L3_GoodGenusOrbits_Good_nonempty
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6d.hex_c2.Thm_Formalism_L2_Herm_ClassTie_nonempty
import Theorems.hex_74.hex_05.Thm_Formalism_L2_SG_Pf_RedBasicsPf_dense
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_PrincipalCompletion_dense
import Theorems.hex_a9.hex_59.Thm_GlobalTheory_Published_ChebotarevDegreeOne_dense
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_28.hex_db.Thm_GlobalTheory_Triple_Reading_nonempty
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2d.hex_d6.Thm_GlobalTheory_ZM_OpenFamily_Covered_dense
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_4a.hex_70.Thm_GroundTheory_LocalField_NormalLatticeData_nonempty
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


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
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso tw)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP
open Sub
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
variable {Q : HeightOneSpectrum (𝓞 E) → Prop}
namespace UpperTheory.Gal.TP
theorem _root_.solution (hCE : CharEx) (hSat : SatAE) (hDI : DenseId) (hCp : CpFacts) (hPA : PeelAll) (hCT : ClTw) (hCL : ContLeft)
    (hSS : SSLeft) (hS : SatPol) (hC : ClConj) : SubtractQ := by
  intro E Ω _ _ _ _ _ _ l _ ι Q hQ n hO hT
  have hO' : ∀ d, Odd d → RowQ Ω Q ι d := fun d hd => (coreAtQ_iff_rowQ hS hSat hC hQ ι d).1 (hO d hd)
  refine (coreAtQ_iff_rowQ hS hSat hC hQ ι n).2 fun U hU lam hl => ⟨?_, fun r hr w hw B hB => ?_⟩
  · obtain ⟨g, w, -, hw, -⟩ := (hQ.dense ∅ Set.finite_empty).nonempty
    obtain ⟨r, hr, -⟩ := atPlaceQ hCE hSat hDI hCp hPA hCT hCL hSS hQ ι n hO' hT U hU lam hl w hw
    exact ⟨r, hr⟩
  · obtain ⟨s, hs, hc⟩ := atPlaceQ hCE hSat hDI hCp hPA hCT hCL hSS hQ ι n hO' hT U hU lam hl w hw
    exact hC E Ω l ι n s r hs.1 (weakIsoQ hSat hQ ι U hU s r hs hr) w _ _ (hc B hB)
end UpperTheory.Gal.TP
