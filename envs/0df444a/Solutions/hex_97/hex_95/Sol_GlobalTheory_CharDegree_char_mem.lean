-- Prove2me | solution 1 for GlobalTheory.CharDegree.char_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:31:45.72259+00:00
-- url     : https://prove2.me/submissions/48d62d29-3313-4991-bbfc-1006b87c37e4

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_6e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharClassGradedDegree
import Theorems.hex_97.hex_2e.Thm_GlobalTheory_CharDegree_aeval_mem
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_CharDegree_comp_aeval_esymm
import Theorems.hex_e3.hex_f8.Thm_GlobalTheory_CxForm_ArRing_IsPull_char
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharDegree
open MvPolynomial
namespace GlobalTheory.CharDegree
theorem _root_.solution {B : BottChern} {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ} {h : IsRegVar p D}
    (R : ArRing B h) {r : ℕ} (E : HermVB p r) {j : ℕ} (φ : symmetricSubalgebra (Fin r) ℚ)
    (hφ : φ.1.IsHomogeneous j) : R.char E φ ∈ R.gr j := by
  obtain ⟨P, rfl⟩ := (esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r)).surjective φ
  have hv (Q : MvPolynomial (Fin r) ℚ) : (esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r) Q).1 =
      aeval (fun i : Fin r => esymm (Fin r) ℚ (i + 1)) Q := esymmAlgHom_apply Q
  have e : weightedHomogeneousComponent (fun i : Fin r => (i : ℕ) + 1) j P = P := by
    apply (esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r)).injective
    apply Subtype.ext
    rw [hv, ← comp_aeval_esymm, ← hv, homogeneousComponent_of_mem hφ, if_pos rfl]
  have e2 : R.char E (esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r) P) = aeval (fun i : Fin r => R.cl E (i + 1)) P :=
    congrArg (aeval (fun i : Fin r => R.cl E (i + 1))) ((esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r)).symm_apply_apply P)
  rw [e2, ← e]
  exact aeval_mem R.gr _ _ (fun i => R.cl_mem E _) (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
end GlobalTheory.CharDegree
