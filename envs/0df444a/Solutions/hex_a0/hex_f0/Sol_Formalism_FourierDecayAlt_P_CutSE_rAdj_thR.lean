-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rAdj_thR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:59.008791+00:00
-- url     : https://prove2.me/submissions/f7c4e8bd-b7ad-4379-ad83-4e26a5032805

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_34.hex_78.Thm_Formalism_FourierDecayAlt_P_CutSE_rAdj_inv
import Theorems.hex_5d.hex_de.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_Tprod_mem
import Theorems.hex_79.hex_71.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_Tvprod_mem
import Theorems.hex_7a.hex_25.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_ofFn_prod_mem
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hLin : RDSIpLin) (hC : RDSCoordAdj) (hF : RDSFnAdj) (hQ : RDSQQAdj) (hX : RDSXiTest) :
    ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (D : B.RealPlaceData P.k P.r Wp Wq), IsData P z z' π π' X μ L st l0 → 1 ≤ l0 → l0 ≤ P.k → D.z = z → D.z' = z' →
    D.π = π → D.π' = π' → 0 < P.r →
    ∀ Y : ℂ, star Y = Y → Y ∈ st.inv → Y + 1 ∈ st.inv → ∀ j, RAdj μ (thR L st Y j) := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hYs hY hY1
  have hL : IpLinAt μ z z' π π' := hLin P.k P.r z z' Wp Wq π π' μ hD.2.1
  let S := rAdjSub hL
  have hc := hC Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  have hp : ∀ l, L.p l ∈ S := fun l => (hc l).1
  have hpb : ∀ l, L.pb l ∈ S := fun l => (hc l).2.1
  have hcc : ∀ l, L.c l ∈ S := fun l => (hc l).2.2.1
  have hci : ∀ l, L.ci l ∈ S := fun l => (hc l).2.2.2.1
  have hcb : ∀ l, L.cb l ∈ S := fun l => (hc l).2.2.2.2.1
  have hcbi : ∀ l, L.cbi l ∈ S := fun l => (hc l).2.2.2.2.2
  have hG : L.GGi ∈ S := hF Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  have hq : ∀ Y a b, st.QQ Y a b ∈ S := hQ Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  have hLS : Fr.IsLevelStart L st := hD.2.2.2.2.2.2.2
  have hx : ∀ Y, st.x Y ∈ S := fun Y => by
    have e : st.x Y = L.GGi * st.QQ Y 1 1 := by rw [hLS.tau Y, ← mul_assoc, L.GGi_GG, one_mul]
    rw [e]; exact S.mul_mem hG (hq Y 1 1)
  have hxi : ∀ Y, star Y = Y → Y ∈ st.inv → st.xi Y ∈ S := fun Y hs hi =>
    rAdj_inv (hx Y) (hLS.x_xi Y hi).1 (hLS.x_xi Y hi).2
      (hX Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr Y hs hi)
  have hT := rds_Tprod_mem S L hp hcc hci
  have hTv := rds_Tvprod_mem S L hpb hcb hcbi
  have hDr : L.Dr ∈ S := rds_ofFn_prod_mem S _ hcc
  have hDrb : L.Drb ∈ S := rds_ofFn_prod_mem S _ hcb
  have hGi : GiR L ∈ S :=
    S.mul_mem (S.mul_mem (rds_ofFn_prod_mem S _ hci) (rds_ofFn_prod_mem S _ hcbi)) hG
  have hR : ∀ Y, RhR L st Y ∈ S := fun Y =>
    S.mul_mem hDrb (S.add_mem (S.mul_mem (hq Y 1 0) (hT Y 0 0)) (S.mul_mem (hq Y 1 1) (hT Y 1 0)))
  have hRv : ∀ Y, RhvR L st Y ∈ S := fun Y =>
    S.mul_mem hDr (S.add_mem (S.mul_mem (hq Y 0 1) (hTv Y 0 0)) (S.mul_mem (hq Y 1 1) (hTv Y 1 0)))
  have hYs1 : star (Y + 1) = Y + 1 := by rw [star_add, hYs, star_one]
  intro j
  fin_cases j
  · exact S.mul_mem hDrb (hTv (Y + 1) 0 0)
  · exact S.mul_mem (S.mul_mem hGi (hxi Y hYs hY)) (hR Y)
  · exact S.mul_mem (S.mul_mem hGi (hxi (Y + 1) hYs1 hY1)) (hRv (Y + 1))
  · exact S.mul_mem hDr (hT Y 0 0)
end Formalism.FourierDecayAlt.P.CutSE
