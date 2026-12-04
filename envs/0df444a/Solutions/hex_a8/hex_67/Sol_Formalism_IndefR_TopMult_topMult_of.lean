-- Prove2me | solution 1 for Formalism.IndefR.TopMult.topMult_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:46.13846+00:00
-- url     : https://prove2.me/submissions/cf8d9f57-6d77-4b3b-8915-f11252d299d2

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_15.hex_cd.Thm_Formalism_IndefR_TopMult_isMultMap_toMap
import Theorems.hex_a8.hex_b1.Thm_Formalism_IndefR_TopMult_exists_adForm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Classical
namespace Formalism.IndefR.TopMult
theorem _root_.solution (R : RealDat D A Ks) (hcX : R.cX.Is) (hprX : IsDualPair R.θ R.MX R.cX R.prX)
    (hHX : R.models_HX) (hinf : IsInfFam R.θ) (hsm : AutFunDefIffSm D) (hsig : D.sp.X'.SigOK)
    (hdef : D.sp.X'.IsDefinite)
    (hani : ∀ (r : ℕ) (C : Matrix (Fin D.sp.X'.rank) (Fin r) D.host.E), ¬ IsIsoFrame D.sp.X' C)
    (hfd : ∀ τ, FiniteDimensional ℂ (R.MX.H τ)) (hst : SmStable R.MX) (hperf : Function.Bijective R.prX)
    (hU : ∀ t, OpenLev D.sp.X' (levEnv _ R.βX (R.datXt t)).J (levEnv _ R.βX (R.datXt t)).χ) :
    TopMultBody R := by
  intro t
  have hlev1 : ∀ k ∈ levS _ R.βX (R.datXt t), k ∈ GfC D.sp.X' ∧
      ∃ hk : (finHom D.sp.X').rangeRestrict k ∈ (levEnv _ R.βX (R.datXt t)).J,
        levChi _ R.βX (R.datXt t) k = (levEnv _ R.βX (R.datXt t)).χ ⟨_, hk⟩ :=
    fun k hk => ⟨hk.1, hk.2, rfl⟩
  have hlev2 : ∀ κ ∈ GfC D.sp.X', ∀ hk : (finHom D.sp.X').rangeRestrict κ ∈ (levEnv _ R.βX (R.datXt t)).J,
      κ ∈ levS _ R.βX (R.datXt t) ∧ levChi _ R.βX (R.datXt t) κ = (levEnv _ R.βX (R.datXt t)).χ ⟨_, hk⟩ :=
    fun κ hκ hk => ⟨⟨hκ, hk⟩, rfl⟩
  rw [LinearMap.range_comp, (hHX t).2.1]
  unfold Mult.MultT Mult.Mult
  apply le_antisymm
  · rintro _ ⟨F, hF, rfl⟩
    refine ⟨PiTensorProduct.lift.symm (R.cX.toMap R.prX F), Submodule.subset_span ?_, LinearEquiv.apply_symm_apply _ _⟩
    exact isMultMap_toMap hcX hprX hinf hsm hsig hdef hani hfd (hU t) hlev1 hF
  · rw [Submodule.map_span_le]
    intro T hT
    obtain ⟨F, hF, hFT⟩ := exists_adForm hcX hprX hinf hperf hst hlev2 hT
    exact ⟨F, hF, hFT⟩
end Formalism.IndefR.TopMult
