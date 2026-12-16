-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.hasRes_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:20:23.376738+00:00
-- url     : https://prove2.me/submissions/7ef15dd4-7416-47f8-b671-fe0836044192

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLattice
import Theorems.hex_7a.hex_cd.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_hasRes_zero
import Theorems.hex_b5.hex_4a.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_hasRes_one
import Theorems.hex_a7.hex_f4.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_hasRes_matMul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_76.hex_09.Thm_GlobalTheory_Mem_Dil_exists_res
import Theorems.hex_52.hex_08.Thm_GlobalTheory_Mem_Dil_val_eq_one
import Theorems.hex_60.hex_d7.Thm_GlobalTheory_QNormal_exists_res
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
section Res
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem hasRes_unique {P : HeightOneSpectrum (𝓞 E)}
    {a : P.adicCompletion E} {c d : 𝓞 E ⧸ P.asIdeal} (hc : HasRes P a c) (hd : HasRes P a d) : c = d := by
  obtain ⟨r, rfl, hr⟩ := hc
  obtain ⟨s, rfl, hs⟩ := hd
  rw [Ideal.Quotient.eq]
  have key : Valued.v (algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E (r - s))) < 1 := by
    have e : algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E (r - s)) =
        (a - algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E s)) -
          (a - algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E r)) := by
      rw [map_sub, map_sub]; ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hs hr)
  by_contra hne
  rw [GlobalTheory.Mem.Dil.val_eq_one hne] at key
  exact lt_irrefl _ key
private theorem hasRes_inv_entry_of_le_one [StarRing E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (t : GL (Fin n) (AfE F E)) (X : GL (Fin n) (𝓞 E ⧸ P.asIdeal))
    (ht : ∀ i j, HasRes P (adAt F P ((t : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ((X : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) i j))
    (hti : ∀ i j, Valued.v (adAt F P (((t⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (i j : Fin n) :
    HasRes P (adAt F P (((t⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j))
      (((X⁻¹ : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) i j) := by
  choose c hc using fun a b => GlobalTheory.Mem.Dil.exists_res P _ (hti a b)
  let Y : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal) := Matrix.of fun a b => Ideal.Quotient.mk P.asIdeal (c a b)
  have hY : ∀ a b, HasRes P (adAt F P (((t⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) a b)) (Y a b) :=
    fun a b => ⟨c a b, rfl, hc a b⟩

  have hXY : (X : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) * Y = 1 := by
    ext a b
    have h1 := hasRes_matMul ht hY a b
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h1
    have h2 : HasRes P (adAt F P ((1 : Matrix (Fin n) (Fin n) (AfE F E)) a b))
        ((1 : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) a b) := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · rw [map_one]; exact hasRes_one P
      · rw [map_zero]; exact hasRes_zero P
    exact hasRes_unique h1 h2
  rw [Units.inv_eq_of_mul_eq_one_right hXY]
  exact hY i j
end Res
end GlobalTheory.Mem.Col2.TC.ChTw.Match
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
section Conj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Conj
end GlobalTheory.Mem.Col2.TC.ChTw.Match
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
end GlobalTheory.Mem.Col2.TC.ChTw.Match
end
end
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
theorem _root_.solution [StarRing E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (t : GL (Fin n) (AfE F E))
    (g : Matrix (Fin n) (Fin n) (AfE F E)) (X : GL (Fin n) (𝓞 E ⧸ P.asIdeal))
    (R : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal))
    (ht : ∀ i j, HasRes P (adAt F P ((t : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ((X : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) i j))
    (hti : ∀ i j, Valued.v (adAt F P (((t⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (hg : ∀ i j, HasRes P (adAt F P (g i j)) (R i j)) (i j : Fin n) :
    HasRes P (adAt F P ((((t⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) * g *
      (t : Matrix (Fin n) (Fin n) (AfE F E))) i j)) ((((X⁻¹ : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) * R *
        (X : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal))) i j) := by
  have hti' := hasRes_inv_entry_of_le_one P t X ht hti
  exact hasRes_matMul (fun a b => hasRes_matMul hti' hg a b) ht i j
end GlobalTheory.Mem.Col2.TC.ChTw.Match
