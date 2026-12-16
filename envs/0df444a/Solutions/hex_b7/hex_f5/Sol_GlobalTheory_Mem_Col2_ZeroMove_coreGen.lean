-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ZeroMove.coreGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:35:17.916833+00:00
-- url     : https://prove2.me/submissions/1191f6f9-6759-4a8c-83a7-9ba1b3fa719b

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_db.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwists
import Definitions.hex_82.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrime
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Definitions.hex_e1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFrames
import Theorems.hex_62.hex_c7.Thm_GlobalTheory_Mem_Col2_ZeroMove_adAt_mul_of_one
import Theorems.hex_45.hex_aa.Thm_GlobalTheory_Mem_Col2_ZeroMove_adAt_mul_congr
import Theorems.hex_0e.hex_ca.Thm_GlobalTheory_Mem_Col2_ZeroMove_adAt_pullV_mul
import Theorems.hex_19.hex_49.Thm_GlobalTheory_Mem_Col2_ZeroMove_comm_of_bc
import Theorems.hex_16.hex_3e.Thm_GlobalTheory_Mem_Col2_ZeroMove_exists_splice
import Theorems.hex_88.hex_c5.Thm_GlobalTheory_Mem_Col2_ZeroMove_carries_of_local
import Theorems.hex_bf.hex_d1.Thm_GlobalTheory_Mem_Col2_ZeroMove_ptFr_eq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_FlagBundle_Mat_mul_inv_rev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_c5.hex_76.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_LocForm_carries_mul
import Theorems.hex_1c.hex_5a.Thm_GlobalTheory_Mem_Col2_extTo_fr
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ZeroMove
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
set_option maxHeartbeats 800000
namespace GlobalTheory.Mem.Col2.ZeroMove
theorem _root_.solution (hc : CMData F E) {n : ℕ} {ST SG Q0 Q1 SQ : Finset (HeightOneSpectrum (𝓞 E))}
    (W : Finset (HeightOneSpectrum (𝓞 F))) (p0 : DecoF E n ST SG Q0) (p1 : DecoF E n ST SG Q1)
    (hdeco : p1.deco = p0.deco) (hQ0 : ∀ P, P ∉ Q0) (hQ1 : ∀ P ∈ Q1, P.under (𝓞 F) ∈ W)
    (hoff : ∀ P, P ∈ ST ∨ P ∈ SG → P.under (𝓞 F) ∉ W) (y k g1 : GL (Fin n) (AfE F E))
    (hk : ∀ v ∈ W, bc (prV (E := E) v) k = 1) (hpt : IsPtOf hc (y * k) (extTo SQ p0))
    (hg1 : IsPtOf hc g1 (extTo SQ p1)) :
    ∃ κ : GL (Fin n) (AfE F E), (∀ v ∉ W, bc (prV (E := E) v) κ = 1) ∧ IsPtOf hc (y * κ * k) (extTo SQ p1) ∧
      IsPtOf hc (y * κ * k) p0 := by
  classical
  have hN : (extTo SQ p1).deco.1.N = (extTo SQ p0).deco.1.N := by
    show p1.deco.1.N = p0.deco.1.N
    rw [hdeco]
  have hxU : (y * k)⁻¹ * g1 ∈ UPts hc.sig 1 (FiniteAdeleRing (𝓞 F) F) :=
    mul_mem (inv_mem hpt.uni) hg1.uni
  have hxC : Formalism.L2.Herm.Carries ((y * k)⁻¹ * g1) (stdLat E n) (stdLat E n) := by
    intro z
    have e1 := hpt.lat (((y * k : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) _) *ᵥ z)
    have e2 := hg1.lat (((y * k : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) _) *ᵥ z)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at e1
    rw [hN] at e2
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← Matrix.mulVec_mulVec, ← e2, e1]
  obtain ⟨κ, hκU, hκin, hκout⟩ := exists_splice hc.sig 1 W ((y * k)⁻¹ * g1) hxU
  have hκC : Formalism.L2.Herm.Carries κ (stdLat E n) (stdLat E n) :=
    carries_of_local _ κ hxC fun v => if hv : v ∈ W then Or.inl (hκin v hv) else Or.inr (hκout v hv)
  have hcomm : κ * k = k * κ :=
    comm_of_bc κ k fun v => if hv : v ∈ W then Or.inr (hk v hv) else Or.inl (hκout v hv)
  have hmv : y * κ * k = y * k * κ := by rw [mul_assoc, hcomm, ← mul_assoc]
  have hof : ∀ P : HeightOneSpectrum (𝓞 E), (P ∈ ST ∨ P ∈ SG) → bc (prV (E := E) (P.under (𝓞 F))) κ = 1 :=
    fun P hP => hκout _ (hoff P hP)
  have hd' : (extTo SQ p1).deco = (extTo SQ p0).deco := hdeco
  have h1 : IsPtOf hc (y * κ * k) (extTo SQ p1) := by
    rw [hmv]
    refine ⟨mul_mem hpt.uni hκU, ?_, fun P x hx i hi => ?_, fun w x hx i => ?_, fun P i j => ?_⟩
    · rw [hN]
      exact GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm.carries_mul hpt.lat hκC
    · rw [adAt_pullV_mul P.1 (y * k) (hof P.1 (Or.inl P.2)), hd']
      exact hpt.f P x (by rw [← hN]; exact hx) i hi
    · rw [adAt_pullV_mul w.1 (y * k) (hof w.1 (Or.inr w.2)), hd']
      exact hpt.be w x (by rw [← hN]; exact hx) i
    · by_cases hv : P.1.under (𝓞 F) ∈ W
      · rw [adAt_mul_congr P.1 (y * k) (hκin _ hv) i j, mul_inv_cancel_left]
        exact hg1.fr P i j
      · have hQa : P.1 ∉ Q1 := fun h => hv (hQ1 _ h)
        rw [adAt_mul_of_one P.1 (y * k) (hκout _ hv) i j, hpt.fr P i j, extTo_fr, extTo_fr,
          ptFr_eq p0 p1 hdeco.symm (hQ0 P.1) hQa]
  refine ⟨κ, hκout, h1, ⟨h1.uni, ?_, fun P x hx i hi => ?_, fun w x hx i => ?_, fun P => absurd P.2 (hQ0 P.1)⟩⟩
  · have e := h1.lat
    rw [hN] at e
    exact e
  · have e := h1.f P x (by rw [hN]; exact hx) i hi
    rw [hd'] at e
    exact e
  · have e := h1.be w x (by rw [hN]; exact hx) i
    rw [hd'] at e
    exact e
end GlobalTheory.Mem.Col2.ZeroMove
