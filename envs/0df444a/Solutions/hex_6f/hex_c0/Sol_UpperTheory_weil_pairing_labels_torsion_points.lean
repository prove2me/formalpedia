-- Prove2me | solution 1 for UpperTheory.weil_pairing_labels_torsion_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:11.065507+00:00
-- url     : https://prove2.me/submissions/abbc4630-9b70-405f-98c7-f830d440a3e2

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_7a.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_WeilPairingLabelsTorsionPoints
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a1.hex_2e.Thm_GlobalTheory_FullLevel_card_torsion
import Theorems.hex_5b.hex_73.Thm_GlobalTheory_GenericKTriv_card_torsion
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_63.hex_14.Thm_GlobalTheory_HTLat_pow_pairT
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f2.hex_e3.Thm_GlobalTheory_PDiv_pow_dvd_sub_digit
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_TorsionFieldExt_card_torsion
import Theorems.hex_ce.hex_dd.Thm_GlobalTheory_TorsionUnram_card_torsion
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_32.hex_95.Thm_GlobalTheory_UU_CubWeil_pow_eq_one
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_tate_free_of_card
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.RootFrame
open scoped NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
private theorem UpperTheory.exists_linear_lift_of_labels {Λ La T M : Type} [CommRing Λ] [AddCommGroup La] [Module Λ La]
    [Module.Projective Λ La] [AddCommGroup T] [Module Λ T] [CommGroup M] (l : T → M) (act : Λ → M → M)
    (lb : La → M) (hl : ∀ s t, l (s + t) = l s * l t) (hla : ∀ (o : Λ) t, l (o • t) = act o (l t))
    (hb : ∀ a b, lb (a + b) = lb a * lb b) (hba : ∀ (o : Λ) a, lb (o • a) = act o (lb a))
    (hs : ∀ a, ∃ t, l t = lb a) : ∃ f : La →ₗ[Λ] T, ∀ a, l (f a) = lb a := by
  let Q : Submodule Λ (La × T) :=
    { carrier := {x | l x.2 = lb x.1}
      add_mem' := fun {x y} hx hy => by
        change l (x.2 + y.2) = lb (x.1 + y.1)
        rw [hl, hb, show l x.2 = lb x.1 from hx, show l y.2 = lb y.1 from hy]
      zero_mem' := by
        change l 0 = lb 0
        have h1 := hl 0 0
        have h2 := hb 0 0
        rw [add_zero] at h1 h2
        rw [left_eq_mul.1 h1, left_eq_mul.1 h2]
      smul_mem' := fun o x hx => by
        change l (o • x.2) = lb (o • x.1)
        rw [hla, hba, show l x.2 = lb x.1 from hx] }
  obtain ⟨h, hh⟩ := Module.projective_lifting_property ((LinearMap.fst Λ La T) ∘ₗ Q.subtype) LinearMap.id
    (fun a => by
      obtain ⟨t, ht⟩ := hs a
      exact ⟨⟨(a, t), ht⟩, rfl⟩)
  refine ⟨(LinearMap.snd Λ La T) ∘ₗ Q.subtype ∘ₗ h, fun a => ?_⟩
  have h1 : (h a).1.1 = a := LinearMap.congr_fun hh a
  have h2 : l (h a).1.2 = lb (h a).1.1 := (h a).2
  rw [h1] at h2
  exact h2
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.RootFrame
open scoped NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (p : ℕ) [Fact p.Prime] (n : ℕ) [StarRing (𝓞 E)] (P : PtP E p) (lb : Dw.La → GlobalTheory.ChTor.Pts P.A.A) (ζ : ℂ_[p]ˣ), 1 ≤ n → IsPrimitiveRoot ζ (p ^ n) → (∀ a b, lb (a + b) = lb a * lb b) → (∀ (o : 𝓞 E) a, lb (o • a) = lb a ≫ P.oA.act o) → (∀ σ : GlobalTheory.ChTor.Pts P.A.A, σ ^ (p ^ n) = 1 ↔ ∃ a, lb a = σ) → (∀ a b, weil P.A (p ^ n) (lb a) (lb b) = ζ ^ Dw.EF a b) → ∃ (f : Dw.La →+ P.T) (u : ℤ_[p]), (∀ a, (f a).lev n = lb a) ∧ (∀ (o : 𝓞 E) a, f (o • a) = P.actT o (f a)) ∧ IsUnit u ∧ ∀ a b, (p : ℤ_[p]) ^ n ∣ pairT P.A P.eps (f a) (f b) - u * (Dw.EF a b : ℤ_[p]) := by
  intro E _ _ _ H Dw p _ n _ P lb ζ hn hζ hadd hact htor hweil
  have hp : p.Prime := Fact.out
  haveI := Dw.proj
  letI : Module (𝓞 E) P.T := Module.compHom P.T P.actT
  obtain ⟨f, hf⟩ := UpperTheory.exists_linear_lift_of_labels (Λ := 𝓞 E) (La := Dw.La) (T := P.T) (fun t => t.lev n)
    (fun o x => x ≫ P.oA.act o) lb (fun _ _ => rfl) (fun _ _ => rfl) hadd hact
    (fun a => (tate_free_of_card p _ _ P.card_torsion).2.1 n _ ((htor _).2 ⟨a, rfl⟩))
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hε := P.eps.isPrimitiveRoot n
  obtain ⟨k, -, hk⟩ := hε.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).2 hζ.pow_eq_one)
  have hcop : k.Coprime (p ^ n) := (hε.pow_iff_coprime (pow_pos hp.pos n) k).1 (hk ▸ hζ)
  refine ⟨f.toAddMonoidHom, (k : ℤ_[p]), hf, fun o a => f.map_smul o a, ?_, fun a b => ?_⟩
  · rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) hcop).symm
  · have h1 := pow_pairT P.A P.eps (f a) (f b) n
    have hfa : (f a).lev n = lb a := hf a
    have hfb : (f b).lev n = lb b := hf b
    rw [hfa, hfb, hweil, ← hk] at h1
    change _ ∣ pairT P.A P.eps (f a) (f b) - _
    generalize pairT P.A P.eps (f a) (f b) = x at h1 ⊢
    have h2 : P.eps.1.lev n ^ ((GlobalTheory.PDiv.digit n x : ℤ) - k * Dw.EF a b) = 1 := by
      rw [zpow_sub, zpow_natCast, h1, zpow_mul, zpow_natCast, mul_inv_cancel]
    obtain ⟨c, hc⟩ := (hε.zpow_eq_one_iff_dvd _).1 h2
    have h3 := congrArg (Int.cast : ℤ → ℤ_[p]) hc
    push_cast at h3
    obtain ⟨d, hd⟩ := GlobalTheory.PDiv.pow_dvd_sub_digit n x
    exact ⟨d + c, by linear_combination hd + h3⟩
end UpperTheory
