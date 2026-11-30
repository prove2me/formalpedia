-- Prove2me | solution 1 for GlobalTheory.VacuumFrameCompare.unram_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:33.936449+00:00
-- url     : https://prove2.me/submissions/aec917cc-b594-44a0-be6b-e33cac334337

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
import Theorems.hex_d7.hex_e2.Thm_GlobalTheory_VacuumFrameCompare_place_unique
import Theorems.hex_db.hex_1b.Thm_GlobalTheory_VacuumFrameCompare_place_orth
import Theorems.hex_9b.hex_ea.Thm_GlobalTheory_VacuumFrameCompare_place_inf
import Theorems.hex_52.hex_36.Thm_GlobalTheory_VacuumFrameCompare_mul_eq_of_orth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {χ : (AE D)ˣ →* Circle} (h : VacuumCharacterDeterminant.UnramInert χ) : RealPointEmbeddings.UnramInert χ := by
  rintro ε ⟨⟨v, hε⟩, hn⟩ x hx hi hi'
  refine h x ?_ hi hi' fun e he => ?_
  · have := congrArg (infPart D) hx
    rw [RingHom.map_mul, place_inf hε, zero_mul, RingHom.map_sub, RingHom.map_one] at this
    exact (sub_eq_zero.1 this.symm)
  · obtain ⟨v', ε', hε', h3⟩ := he.2.2
    have hv : v' ≠ v := fun hv => hn ⟨e, he, by subst hv; rw [h3, place_unique hε' hε]⟩
    have h4 : (e + cA D e) * algebraMap (AF D.host.F) (AE D) ε = 0 := by
      rw [h3, ← map_mul, place_orth hε' hε hv, map_zero]
    exact mul_eq_of_orth hx h4 he.1 he.2.1
end GlobalTheory.VacuumFrameCompare
