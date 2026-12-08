-- Prove2me | solution 2 for GlobalTheory.SignsAtTypePrimes.signsAtG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:57:18.731351+00:00
-- url     : https://prove2.me/submissions/69cdc8a5-aa48-439a-8178-7876d700e4b6

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAddCharPlaceIdempotentDivPrime
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Theorems.hex_13.hex_57.Thm_GlobalTheory_SignsAtTypePrimes_factor
import Theorems.hex_83.hex_88.Thm_GlobalTheory_SignsAtTypePrimes_supSum_map
import Theorems.hex_a7.hex_51.Thm_GlobalTheory_SignsAtTypePrimes_parabolicCharacter_eq_prod_superdiagonalSum
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f5.hex_94.Thm_Formalism_IndefR_Links_HMod_factor
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e3.hex_cf.Thm_Formalism_L2_DIV_LvlTie_eC_eq
import Theorems.hex_e5.hex_2b.Thm_Formalism_L2_DIV_psiWeil_iff
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SignsAtTypePrimes
namespace GlobalTheory.SignsAtTypePrimes
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), IsStdChar D R.ψ (-1) → PsiPPTie D F.P0 F.ψ0 F.P1 F.ψ1 (R.eG.trans cG) → (∃ (plg : (Σ k : Fin 2, D.nd.PlG k) ≃ R.Pg) (iso : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), ZMod (D.host.g kv.1) ≃+* kP (plg kv).1), (∀ kv, ((plg kv : R.Pg) : Pl D.host.E) = D.naut.plGw kv.1 kv.2) ∧ (∀ kv, R.C.P.Div kv.1 (plg kv).1) ∧ ∀ g kv, R.eG g (plg kv) = Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) ((R.eG.trans cG) g kv)) → Mi.SignsAtG R F := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F cG hψ hT hplg
  obtain ⟨plg, iso, hpl, -, heG⟩ := hplg
  obtain ⟨Pg, pl, res, ψ, eC, hL, hW⟩ := hT
  have hχ := (psiWeil_iff D Pg pl res ψ).1 hW
  intro e he u
  have hu : eC u ∈ (Formalism.L2.DIV.P0 Pg D.R.r ψ).H := (hL.p0 u).1 u.2
  rw [hL.chi0 u hu, parabolicCharacter_eq_prod_superdiagonalSum, map_prod, ← Equiv.prod_comp pl, ← Equiv.prod_comp plg]
  refine Finset.prod_congr rfl fun kv _ => ?_
  rw [hL.eC_eq (u : G) kv, heG (u : G) kv]
  have e1 : ((Matrix.GeneralLinearGroup.map (res kv).symm.toRingHom ((R.eG.trans cG) (u : G) kv) :
      GL (Fin D.R.r) (kP (pl kv).1)) : Matrix (Fin D.R.r) (Fin D.R.r) (kP (pl kv).1)) =
      ((((R.eG.trans cG) (u : G) kv) : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))).map (res kv).symm.toRingHom := rfl
  have e2 : ((Formalism.UG.bc (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) ((R.eG.trans cG) (u : G) kv) :
      GL (Fin D.R.r) (kP (plg kv).1)) : Matrix (Fin D.R.r) (Fin D.R.r) (kP (plg kv).1)) =
      ((((R.eG.trans cG) (u : G) kv) : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))).map (iso kv : ZMod (D.host.g kv.1) →+* kP (plg kv).1) := rfl
  rw [e1, e2, supSum_map, supSum_map]
  exact factor R.ψ hψ kv.1 ((hL.place kv).trans (hpl kv).symm) (res kv) (iso kv) (ψ (pl kv).1) (hχ kv)
    (hL.gen _ (pl kv).2) (he (plg kv)) _
end GlobalTheory.SignsAtTypePrimes
