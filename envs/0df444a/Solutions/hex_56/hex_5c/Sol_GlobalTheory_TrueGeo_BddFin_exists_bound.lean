-- Prove2me | solution 1 for GlobalTheory.TrueGeo.BddFin.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:56:04.150487+00:00
-- url     : https://prove2.me/submissions/8e8cd45c-08a0-4e45-aa2b-027150f8b64a

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPoint
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Theorems.hex_3f.hex_38.Thm_GlobalTheory_TrueGeo_BddFin_exists_bound_affine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.BddFin
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.BddFin
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (p : X ⟶ Sp (𝓞 F)) {ι : Type}
    (U : ι → X.Opens) (hU : ∀ x, ∃ i, x ∈ U i) (h : ι → X.functionField)
    (hgen : ∀ i, ∀ z ∈ U i, (p z).asIdeal = ⊥ → RegAt z (h i)) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (yt : Sp e.O ⟶ X),
      (spMap e.O.subtype ≫ yt) ≫ p =
        spMap (algebraMap F (AlgebraicClosure F)) ≫ spMap (algebraMap (𝓞 F) F) →
      ∃ i, ⊤ ≤ yt ⁻¹ᵁ U i ∧ (RegAt (below (spMap e.O.subtype ≫ yt)) (h i) →
      NumberField.HeightOneSpectrum.adicAbv F v a * e.w (valAt (spMap e.O.subtype ≫ yt) (h i)) ≤ 1) := by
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
  refine ⟨i x, h₁.trans (Scheme.Hom.preimage_mono _ (hWU x)), fun hr => le_trans ?_ (hb x v e yt hy hr h₁)⟩
  refine mul_le_mul_of_nonneg_right ?_ (e.w.nonneg _)
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a hx
  rw [hc, show ((a x * c : 𝓞 F) : F) = a x * c from map_mul (algebraMap (𝓞 F) F) _ _, map_mul]
  exact mul_le_of_le_one_right (AbsoluteValue.nonneg _ _)
    (v.adicAbv_coe_le_one (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) c)
end GlobalTheory.TrueGeo.BddFin
