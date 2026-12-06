-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.TemperedCharPol.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:45.273743+00:00
-- url     : https://prove2.me/submissions/4b31c52b-1340-4319-a612-8343b9196cc7

import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilRepEquivOfCharpolyEq
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedWeightSpaceBoundStatement
import Definitions.hex_5d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneWeightSpaceStableStatement
import Definitions.hex_16.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecompositionStatement
import Definitions.hex_bc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveStrandComplementLefschetzStatement
import Definitions.hex_7a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneDirectSumOfComplStatement
import Definitions.hex_60.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedTopWeightStrandStatement
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSumStatement
import Definitions.hex_ae.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsComplOfTempered
import Theorems.hex_ad.hex_e9.Thm_GlobalTheory_WeilDeligne_TemperedCharPol_step
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_AboveL_weil_rep_equiv_of_charpoly_eq
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_MemLoc_KerAll_step
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TemperedCharPol
open GlobalTheory.WeilDeligne.PrimDecomp Module
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.WeilDeligne.TemperedCharPol
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x y : WD h), x.tempered → y.tempered → (∀ g : Weil h, x.charPol g = y.charPol g) → x = y := by
  intro E Ω _ _ _ _ _ A w h
  have key : ∀ d : ℕ, ∀ x y : WD h, x.lpDim = d → x.tempered → y.tempered →
      (∀ g, x.charPol g = y.charPol g) → x = y := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro x y hxd hx hy hc
      induction x using WD.ind with
      | hP n a =>
      induction y using WD.ind with
      | hP n' b =>
      rw [WD.tempered_mk] at hx hy
      rw [WD.lpDim_mk] at hxd
      obtain ⟨e, he⟩ := GlobalTheory.AboveL.weil_rep_equiv_of_charpoly_eq E Ω A w h n n' a b
        (fun σ => by rw [← WD.charPol_mk, ← WD.charPol_mk]; exact hc σ)
      exact step (fun x y hxy => ih _ hxy x y rfl) a b hxd hx hy e he
  exact fun x y => key _ x y rfl
end GlobalTheory.WeilDeligne.TemperedCharPol
