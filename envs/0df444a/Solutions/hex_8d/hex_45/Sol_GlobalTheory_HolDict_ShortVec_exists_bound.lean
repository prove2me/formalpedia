-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:41.769598+00:00
-- url     : https://prove2.me/submissions/a4567978-ece8-477f-b649-400f563e5264

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_19.hex_64.Thm_GlobalTheory_HolDict_ShortVec_exists_rat_vec
import Theorems.hex_c7.hex_be.Thm_GlobalTheory_HolDict_ShortVec_map_finPr
import Theorems.hex_aa.hex_e5.Thm_GlobalTheory_HolDict_ShortVec_map_finPr_of_mem
import Theorems.hex_21.hex_5f.Thm_GlobalTheory_HolDict_ShortVec_finPr_incA
import Theorems.hex_e2.hex_2f.Thm_GlobalTheory_HolDict_ShortVec_map_infPr
import Theorems.hex_a9.hex_a9.Thm_GlobalTheory_HolDict_ShortVec_infPr_incA
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_HolDict_ShortVec_exists_place_large
import Theorems.hex_21.hex_fb.Thm_GlobalTheory_HolDict_ShortVec_norm_mulVec_le
import Theorems.hex_c5.hex_2c.Thm_GlobalTheory_HolDict_ShortVec_archM_of_mem
import Theorems.hex_d2.hex_c7.Thm_GlobalTheory_HolDict_ShortVec_archM_inv
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.HolDict.ShortVec
theorem _root_.solution (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (hθ : IsInfFam θ)
    {ξ : Fin V.rank → D.host.E} (hξ : IsoVec V ξ) {a : GA D V} (ha : a ∈ GfC V) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ GQ V, ∀ z ∈ ZI V ξ, ∀ u ∈ GinfC V, ∀ δ : ℝ,
      (∀ τ i, ‖((archM V (θ τ) u)⁻¹.mulVec (fun j => tauE D τ (ξ j))) i‖ ≤ δ) →
      1 ≤ C * (δ * (height θ V (γ * (z * a * u)) : ℝ) ^ 2) := by
  obtain ⟨C, hC, h₀⟩ := exists_place_large (V := V) θ
    (((matHom V a⁻¹).1.map (finPr D)).mulVec fun i => finPr D (incA D (ξ i)))
  refine ⟨C * (V.rank + 1), by positivity, fun γ hγ z hz u hu δ hδ => ?_⟩
  obtain ⟨η, hη, h⟩ := exists_rat_vec hξ hγ
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hη
  have hf := congrFun (h z hz a u (finPr D)) i
  rw [map_finPr_of_mem ((GinfC V).inv_mem hu), one_mulVec, map_finPr (γ * (z * a * u)), finPr_incA] at hf
  obtain ⟨τ, hτ⟩ := h₀ (γ * (z * a * u)) (η i) i hi hf
  have he : ∀ x, ((θ τ).comp (infPr D)) (incA D x) = tauE D τ x := fun x => by
    rw [RingHom.comp_apply, infPr_incA]; exact (hθ τ).1 x
  have hr := congrFun (h z hz a u ((θ τ).comp (infPr D))) i
  rw [map_infPr, map_infPr, map_infPr, archM_of_mem _ ((GfC V).inv_mem ha), one_mulVec, archM_inv, he,
    funext fun i => he (ξ i)] at hr
  have hb := norm_mulVec_le θ τ (γ * (z * a * u)) _ (hδ τ) i
  rw [← hr] at hb
  generalize (height θ V (γ * (z * a * u))) = H at hb hτ ⊢
  calc (1 : ℝ) ≤ _ := hτ
    _ ≤ C * H * ((V.rank + 1) * (H * δ)) := by gcongr
    _ = _ := by ring
end GlobalTheory.HolDict.ShortVec
