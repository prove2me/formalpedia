-- Prove2me | solution 1 for GlobalTheory.FinVac.exists_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:22.430964+00:00
-- url     : https://prove2.me/submissions/d12bae88-bc55-459d-8929-cda22ec206a6

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Definitions.hex_c1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoFinitePlaceTruncationAdeleE
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_f1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplitStatement
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_74.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplitting
import Theorems.hex_d1.hex_70.Thm_GlobalTheory_FinVac_units_tendsto
import Theorems.hex_cf.hex_f6.Thm_GlobalTheory_FinVac_cut_mul
import Theorems.hex_b1.hex_85.Thm_GlobalTheory_FinVac_cut_entry
import Theorems.hex_94.hex_bf.Thm_GlobalTheory_FinVac_cut_supp
import Theorems.hex_38.hex_83.Thm_GlobalTheory_FinVac_infPart_entry
import Theorems.hex_1f.hex_c9.Thm_GlobalTheory_FinVac_idS_cons
import Theorems.hex_b7.hex_9c.Thm_GlobalTheory_FinVac_idS_orth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_0f.hex_39.Thm_GlobalTheory_LevelOpen_exists_cut
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_RatSubst_mt_one
import Theorems.hex_78.hex_e8.Thm_GlobalTheory_SplitCharTrivial_exists_cut
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_93.hex_27.Thm_GlobalTheory_SplitDetCharacter_cut_mul
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_30.hex_7a.Thm_GlobalTheory_UnitaryIdemCut_exists_cut
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_VecInv_tendsto_truncation
import Theorems.hex_a9.hex_5e.Thm_GlobalTheory_VolHeckeCompare_exists_cut
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_e8.hex_10.Thm_UpperTheory_MUQ_add_const
import Theorems.hex_ff.hex_da.Thm_UpperTheory_MU_add_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory.VecInv GlobalTheory.GeoActCompare.TameConj
open GlobalTheory GlobalTheory.FinVac
variable {D : D7}
variable {ε : HeightOneSpectrum (𝓞 D.host.F) → AF D.host.F} (hε : ∀ v, IsPlaceIdem D v (ε v))
include hε
namespace GlobalTheory.FinVac
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) :
    ∃ κ : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D V → GA D V,
      (∀ g, κ ∅ g = 1) ∧
      (∀ v s (hv : v ∉ s) g, κ (Finset.cons v s hv) g = κ {v} g * κ s g) ∧
      (∀ v g, Stab V β g → Stab V β (κ {v} g) ∧ SuppPl (ε v) V (κ {v} g) ∧ Formalism.L2.Theta.mt V (κ {v} g) =
        idS ε {v} • Formalism.L2.Theta.mt V g + (1 - idS ε {v}) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D))) ∧
      ∀ g, Stab V β g → Filter.Tendsto (fun s => κ s g) Filter.atTop (nhds g) := by
  choose κ hκ using fun s => GlobalTheory.UnitaryIdemCut.exists_cut D V β _ (sum_place_idem hε s)
  have inj : ∀ {g h : GA D V}, Formalism.L2.Theta.mt V g = Formalism.L2.Theta.mt V h → g = h := fun e => Subtype.ext (Units.ext e)
  have lim : ∀ g, Stab V β g → Filter.Tendsto (fun s => Formalism.L2.Theta.mt V (κ s g)) Filter.atTop
      (nhds (Formalism.L2.Theta.mt V g)) := fun g hg => by
    have : ContinuousAdd (AE D) := ModuleTopology.continuousAdd (AF D.host.F) (AE D)
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := (GlobalTheory.VecInv.tendsto_truncation D ε hε _ (infPart_entry V hg.1 i j)).add_const
      ((1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) i j)
    rw [Matrix.sub_apply, sub_add_cancel] at h
    refine h.congr fun s => ?_
    rw [(hκ s g).1, cut_entry, Matrix.sub_apply]
  refine ⟨fun s g => κ s g, fun g => inj ?_, fun v s hv g => inj ?_,
    fun v g hg => ⟨(hκ _ g).2 hg, ?_, (hκ _ g).1⟩,
    fun g hg => tendsto_subtype_rng.2 (units_tendsto (lim g hg) ?_)⟩
  · rw [(hκ _ g).1, Finset.sum_empty, RingHom.map_zero, zero_smul, sub_zero, one_smul, zero_add,
      GlobalTheory.AdelicLatMove.mt_one]
  · rw [GlobalTheory.AdelicLatMove.mt_mul, (hκ _ g).1, (hκ _ g).1, (hκ _ g).1]
    change idS ε _ • _ + (1 - idS ε _) • _ = _
    rw [idS_cons]
    exact cut_mul (idS_orth hε hv) _
  · intro i j
    rw [(hκ _ g).1, Finset.sum_singleton]
    refine cut_supp ?_ _ i j
    rw [← RingHom.map_mul, placeIdem_idem (hε v)]
  · refine (lim g⁻¹ hg.inv).congr fun s => ?_
    rw [MonoidHom.map_inv]
    rfl
end GlobalTheory.FinVac
