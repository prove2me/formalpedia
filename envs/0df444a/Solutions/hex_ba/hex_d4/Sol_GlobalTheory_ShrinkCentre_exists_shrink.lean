-- Prove2me | solution 1 for GlobalTheory.ShrinkCentre.exists_shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:28:45.225619+00:00
-- url     : https://prove2.me/submissions/38c8a063-594b-42e4-866f-2beb02ef42f1

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocusStatement
import Definitions.hex_3f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimGenerizationDropStatement
import Definitions.hex_64.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenAvoidingNonGenericStatement
import Definitions.hex_72.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnUnitNearGenerization
import Theorems.hex_b9.hex_1e.Thm_GlobalTheory_ShrinkCentre_traitOrdPt_of_isUnit
import Theorems.hex_7b.hex_53.Thm_GlobalTheory_ShrinkCentre_isUnit_germ_of_dim_zero
import Theorems.hex_6b.hex_84.Thm_GlobalTheory_ShrinkCentre_mem_abLocus_of_dim_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_IsQuasiRegularSeq_of_associated
import Theorems.hex_55.hex_80.Thm_GlobalTheory_ModelRelCompare_densePart
import Theorems.hex_60.hex_74.Thm_GlobalTheory_PrimitiveRegular_mem_basicOpen
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_QuotModel_densePart
import Theorems.hex_45.hex_af.Thm_GlobalTheory_T_exists_open_avoiding_non_generic
import Theorems.hex_24.hex_3c.Thm_GlobalTheory_T_isOpen_abelian_locus
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_T_krull_dim_generization_drop
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_TorRef_TraitOrdPt_of_associated
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShrinkCentre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.ShrinkCentre
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ), (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)), HasCones Cn Z → HasLinForms Cn φ → ∀ (z : Z.X) (U : Z.X.Opens) (f : Γ(Z.X, U)), z ∈ U → IsRegularFn f → (∀ q ∈ U, q ⤳ z → ringKrullDim (Z.X.presheaf.stalk q) ≤ 1 → TraitOrdPt φ Z U f q) → ∃ (V : Z.X.Opens) (hVU : V ≤ U), z ∈ V ∧ ∀ q ∈ V, ringKrullDim (Z.X.presheaf.stalk q) ≤ 1 → TraitOrdPt φ Z V (resG Z.X hVU f) q := by
  intro E _ _ _ H D l Xo c Z Cn φ _ _ z U f hz hf hyp
  haveI : IsLocallyNoetherian Z.X := (GlobalTheory.ModelRelCompare.densePart Z (GlobalTheory.CoeffRings.coeff_isDedFrac E H l c).1).1
  obtain ⟨V, hVU, hzV, hV⟩ := GlobalTheory.T.exists_open_avoiding_non_generic Z.X (fun q => ringKrullDim (Z.X.presheaf.stalk q) ≤ 1)
    ((Z.X.basicOpen f : Set Z.X) ∩ abLocus Z.t.G) ((Z.X.basicOpen f).isOpen.inter (GlobalTheory.T.isOpen_abelian_locus Z)) U z hz
    fun q hq hd η hη hne => by
      have hd0 := GlobalTheory.T.krull_dim_generization_drop Z.X q η hη hne hd
      have hηU : η ∈ U := hη.mem_open U.isOpen hq
      exact ⟨(Z.X.mem_basicOpen f η hηU).2 (isUnit_germ_of_dim_zero hf η hηU hd0), mem_abLocus_of_dim_zero Z η hd0⟩
  refine ⟨V, hVU, hzV, fun q hq hd => ?_⟩
  rcases hV q hq hd with ⟨hb, hab⟩ | hs
  · have hu := (Z.X.mem_basicOpen f q (hVU hq)).1 hb
    refine traitOrdPt_of_isUnit φ Z V _ q hq ?_ hab
    rw [germ_resG]; exact hu
  · exact TraitOrdPt.of_associated hq (hVU hq) (by rw [germ_resG]) (hyp q (hVU hq) hs hd)
end GlobalTheory.ShrinkCentre
