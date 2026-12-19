-- Prove2me | solution 1 for GlobalTheory.TorRef.exists_isPhiDiv_of_cones
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:41:03.936373+00:00
-- url     : https://prove2.me/submissions/c1b16d48-504e-40c1-b756-855ad6a879d5

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_69.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrderStatement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrderCompatibleStatement
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_98.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormsOnCones
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_74.hex_45.Thm_GlobalTheory_Cartier_IsRegularFn_associated_of_germ
import Theorems.hex_2b.hex_18.Thm_GlobalTheory_CharRank_finrank_le_min
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_75.hex_95.Thm_GlobalTheory_Forms_projective_of_int
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_1c.hex_8b.Thm_GlobalTheory_T_exists_regular_function_trait_order
import Theorems.hex_22.hex_46.Thm_GlobalTheory_T_trait_order_compatible
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_69.hex_6e.Thm_ReciprocityTheory_PGsh_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (Z : GMod Xo c)
    (Cn : ∀ (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X] [Module.Finite (NumberField.RingOfIntegers E) X] (m : ℕ),
      (Fin m → LinearMap.BilinForm ℤ X) → Prop) (ψ : GlobalTheory.LocM.InvFun (NumberField.RingOfIntegers E)),
    (∀ (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X] [Module.Finite (NumberField.RingOfIntegers E) X]
        [Module.Projective (NumberField.RingOfIntegers E) X], Module.finrank (NumberField.RingOfIntegers E) X ≤ min D.p D.q →
      ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), Cn X m γ →
        ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, ∀ be : LinearMap.BilinForm ℤ X, (∀ y z, be y z = be z y) →
          (∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ GlobalTheory.PolFan.toReal be = ∑ i, c i • GlobalTheory.PolFan.toReal (γ i)) →
            ψ.evalZ be = ℓ be ∧ 0 ≤ ℓ be) →
    HasCones Cn Z → ∃ BD, IsPhiDiv ψ Z BD := by
  intro E _ _ _ H D l Xo c Z Cn ψ hℓ hC
  let Cn' : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ),
      (Fin m → LinearMap.BilinForm ℤ X) → Prop :=
    fun X _ _ _ m γ => Cn X m γ ∧ Module.Projective (𝓞 E) X ∧ Module.finrank (𝓞 E) X ≤ min D.p D.q
  have hC' : HasCones Cn' Z := by
    intro z
    obtain ⟨R, i1, i2, i3, ξ, t, mt, P, m, γ, hCN, hz, hEt, hFU, hTI, hCn, hIn⟩ := hC z
    refine ⟨R, i1, i2, i3, ξ, t, mt, P, m, γ, hCN, hz, hEt, hFU, hTI, ⟨hCn, ?_, ?_⟩, hIn⟩
    · exact GlobalTheory.Forms.projective_of_int (𝓞 E) P.D.toPre.X
    · exact GlobalTheory.CharRank.finrank_le_min E H D l Xo c Z R ξ t mt P hCN hEt hFU hTI
  have hLF : HasLinForms Cn' ψ := by
    intro X _ _ _ m γ hX
    obtain ⟨hCn, hP, hr⟩ := hX
    haveI := hP
    obtain ⟨ℓ, hℓ'⟩ := hℓ X hr m γ hCn
    exact ⟨ℓ, fun be hs c hc he => ⟨(hℓ' be hs ⟨c, hc, he⟩).2, (hℓ' be hs ⟨c, hc, he⟩).1.symm⟩⟩
  choose U hz f hreg hord using GlobalTheory.T.exists_regular_function_trait_order Z Cn' ψ hC' hLF
  let BD : GlobalTheory.EffCartierData Z.X :=
    { ι := Z.X
      U := U
      f := f
      cover := eq_top_iff.2 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hz z⟩
      regular := hreg
      assoc := fun i j => ((hreg i).resG _).associated_of_germ ((hreg j).resG _) fun x hx => by
        rw [germ_resG, germ_resG]
        obtain ⟨u, hu⟩ := GlobalTheory.T.trait_order_compatible Z Cn' ψ hC' _ _ _ _ (hreg i) (hreg j) (hord i) (hord j) x hx.1 hx.2
        rw [← hu]
        exact (Ideal.span_singleton_mul_right_unit u.isUnit _).symm }
  refine ⟨BD, ?_⟩
  intro W _ _ _ hW ϖ hϖ χ t m P hj be hbe hmon
  obtain ⟨n, hn, e⟩ := hord (χ (closedPoint W)) W hW ϖ hϖ χ t m P hj be hbe hmon (hz _)
  refine ⟨n, hn, ?_⟩
  rw [idlAlong, GlobalTheory.EffCartierData.stalkId_idealSheaf BD (χ (closedPoint W)) _ (hz _), Ideal.map_span,
    Set.image_singleton]
  exact Ideal.span_singleton_eq_span_singleton.2 e
end GlobalTheory.TorRef
