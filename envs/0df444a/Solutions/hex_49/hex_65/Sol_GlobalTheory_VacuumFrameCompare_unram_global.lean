-- Prove2me | solution 1 for GlobalTheory.VacuumFrameCompare.unram_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:04:46.748096+00:00
-- url     : https://prove2.me/submissions/2cb335aa-dc73-41e0-828a-62d65d179734

import Mathlib
import Definitions.hex_5a.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VacuumCharacterDeterminant
import Definitions.hex_cb.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GammaMembershipConditions
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_e5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualCLatP
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_f6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOfOrth
import Theorems.hex_62.hex_fd.Thm_GlobalTheory_VacuumFrameCompare_place_idem
import Theorems.hex_48.hex_b2.Thm_GlobalTheory_VacuumFrameCompare_cut_add
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_VacuumFrameCompare_cut_eq_self
import Theorems.hex_da.hex_41.Thm_GlobalTheory_VacuumFrameCompare_offE_insert
import Theorems.hex_85.hex_a9.Thm_GlobalTheory_VacuumFrameCompare_offE_empty
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_VacuumFrameCompare_tendsto_cut
import Theorems.hex_cf.hex_ae.Thm_GlobalTheory_VacuumFrameCompare_exists_place
import Theorems.hex_a6.hex_36.Thm_GlobalTheory_VacuumFrameCompare_local_eq_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open GlobalTheory.Ker GlobalTheory.IndefiniteRowSideFullHecke Filter Topology
open scoped TensorProduct ComplexConjugate ComplexOrder Classical ENNReal
open GlobalTheory GlobalTheory.VacuumFrameCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacuumFrameCompare
theorem _root_.solution {χ : (AE D)ˣ →* Circle} (hχ : Continuous χ) (h : RealPointEmbeddings.UnramInert χ) :
    VacuumCharacterDeterminant.UnramInert χ := by
  intro x hinf hi hi' hs
  have key : ∀ S, χ (cut (offE D S) (offE_idem S) x) = χ x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [cut_eq_self _ x (offE_empty (by rw [RingHom.map_sub, hinf, RingHom.map_one, sub_self]))]
    | insert v S hv ih =>
      obtain ⟨ε, hε⟩ := exists_place v
      have hid : algebraMap (AF D.host.F) (AE D) ε * algebraMap (AF D.host.F) (AE D) ε =
          algebraMap (AF D.host.F) (AE D) ε := by rw [← map_mul, place_idem hε]
      obtain ⟨e1, e2⟩ := offE_insert hv hε
      rw [← ih, cut_add (offE_idem S) (offE_idem _) hid e1 e2, map_mul, local_eq_one h hi hi' hs hε hid, mul_one]
  have h1 := (hχ.tendsto 1).comp (tendsto_cut x)
  rw [map_one] at h1
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun S => (key S).symm) h1
end GlobalTheory.VacuumFrameCompare
