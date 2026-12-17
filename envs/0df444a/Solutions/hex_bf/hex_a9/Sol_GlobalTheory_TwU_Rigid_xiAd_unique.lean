-- Prove2me | solution 1 for GlobalTheory.TwU.Rigid.xiAd_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:30.635972+00:00
-- url     : https://prove2.me/submissions/c2a9c6ca-5f33-47dc-b4a7-b6e6a05b7929

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_11.hex_32.Thm_GlobalTheory_TwU_Rigid_exists_decomp
import Theorems.hex_34.hex_27.Thm_GlobalTheory_TwU_Rigid_muT_unique
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_82.hex_2a.Thm_Formalism_L2_DIV_det_in_unitary_one
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_37.hex_8a.Thm_GlobalTheory_Mem_FinOrder_exists_decomp
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_01.hex_bd.Thm_GlobalTheory_TwU_AdLawAt_mu_ne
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
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.Rigid
open _root_.Formalism.UG _root_.Formalism.L2.Col _root_.Formalism.L2.PairingIndexBounds.F _root_.Formalism.MainNotions.G.KAat _root_.Formalism.L2.Forms _root_.Formalism.L2.Ker _root_.Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix _root_.Formalism.BasicNotions _root_.Formalism.MainNotions _root_.Formalism.MainNotions.G
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {dtU : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm →* D.Dt} {a : 𝓞 D.host.E}
set_option maxHeartbeats 1000000
namespace GlobalTheory.TwU.Rigid
theorem _root_.solution {Xi Xi' : AdDatum St} {m m' : ℕ → (AfE D.host.F D.host.E)ˣ → ℂ} (H : AdLawAt A dtU a Xi m) (H' : AdLawAt A dtU a Xi' m') :
    Xi = Xi' := by
  funext i hi β β' x x' z
  obtain ⟨c, rfl, γ, hγ, κ, e⟩ := exists_decomp i _ β x
  obtain ⟨c', rfl, γ', hγ', κ', e'⟩ := exists_decomp (i + 1) hi β' x'
  have hκ := (((St i _).K _).lev.U_eq κ.1).1 κ.2
  have hκ' := (((St (i + 1) hi).K _).lev.U_eq κ'.1).1 κ'.2
  let x₁ := (St i (Nat.le_of_succ_le hi)).y c * ⟨κ.1, hκ.1⟩
  let x₁' := (St (i + 1) hi).y c' * ⟨κ'.1, hκ'.1⟩
  rw [H.rat i hi _ _ x₁ x₁' x x' γ hγ γ' hγ' e e', H'.rat i hi _ _ x₁ x₁' x x' γ hγ γ' hγ' e e']
  generalize inFr _ _ z = w
  have d := Formalism.L2.DIV.det_in_unitary_one D.host.F D.host.E (sigD D) _ _ (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D i (Nat.le_of_succ_le hi)) κ.1 hκ.1
  have d' := Formalism.L2.DIV.det_in_unitary_one D.host.F D.host.E (sigD D) _ _ (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D (i + 1) hi) κ'.1 hκ'.1
  have l := H.lev i hi _ _ _ _ x₁ x₁' κ κ' rfl rfl w
  have l' := H'.lev i hi _ _ _ _ x₁ x₁' κ κ' rfl rfl w
  rw [H.read] at l
  rw [H'.read, ← muT_unique H H' hi d, ← muT_unique H H' hi d', ← l] at l'
  exact (mul_left_cancel₀ (mul_ne_zero (H.mu_ne hi d') (Units.ne_zero _)) l').symm
end GlobalTheory.TwU.Rigid
