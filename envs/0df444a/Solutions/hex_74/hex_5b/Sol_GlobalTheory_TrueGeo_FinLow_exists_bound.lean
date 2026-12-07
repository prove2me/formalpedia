-- Prove2me | solution 1 for GlobalTheory.TrueGeo.FinLow.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:02:15.593977+00:00
-- url     : https://prove2.me/submissions/5b7cb4ba-9da1-4809-be61-d423f0f40960

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
import Theorems.hex_33.hex_31.Thm_GlobalTheory_TrueGeo_FinLow_exists_bound_affine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_3f.hex_38.Thm_GlobalTheory_TrueGeo_BddFin_exists_bound_affine
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinLow
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.FinLow
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (p : X ⟶ Sp (𝓞 F)) {ι : Type}
    (U : ι → X.Opens) (hU : ∀ x, ∃ i, x ∈ U i) {κ : Type} [Fintype κ] (h : ι → κ → X.functionField)
    (hgen : ∀ i, ∀ z ∈ U i, (p z).asIdeal = ⊥ → (∀ j, RegAt z (h i j)) ∧ ∃ j, UnitAt z (h i j)) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (yt : Sp e.O ⟶ X),
      (spMap e.O.subtype ≫ yt) ≫ p =
        spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) →
      ∃ i, ⊤ ≤ yt ⁻¹ᵁ U i ∧ ((∀ j, RegAt (below (spMap e.O.subtype ≫ yt)) (h i j)) →
      ∃ j, NumberField.HeightOneSpectrum.adicAbv F v a ≤ e.w (valAt (spMap e.O.subtype ≫ yt) (h i j))) := by
  classical
  choose i hi using hU
  choose W hW hxW hWU using fun x => Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens (hi x)
  choose a ha hb using fun x => exists_bound_affine p (hW x) (hxW x) (h (i x))
    fun z hz => hgen _ z (hWU x hz)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩
  refine ⟨∏ x ∈ t, a x, Finset.prod_ne_zero_iff.2 fun x _ => ha x, fun v e yt hy => ?_⟩
  obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (yt (IsLocalRing.closedPoint e.O))))
  have h₁ := (Points.le_preimage_iff yt (W x)).2 hm
  refine ⟨i x, h₁.trans (Scheme.Hom.preimage_mono _ (hWU x)), fun hr =>
    (hb x v e yt hy hr h₁).imp fun j hj => le_trans ?_ hj⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a hx
  rw [hc, show ((a x * c : 𝓞 F) : F) = a x * c from map_mul (algebraMap (𝓞 F) F) _ _, map_mul]
  exact mul_le_of_le_one_right (AbsoluteValue.nonneg _ _)
    (v.adicAbv_coe_le_one (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) c)
end GlobalTheory.TrueGeo.FinLow
