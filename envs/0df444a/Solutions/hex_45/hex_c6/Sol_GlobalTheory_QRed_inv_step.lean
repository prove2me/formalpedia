-- Prove2me | solution 1 for GlobalTheory.QRed.inv_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:39:29.960156+00:00
-- url     : https://prove2.me/submissions/a39e0ea8-1308-4f74-b498-91e30e1128bf

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalInvariantIntegralsSymmetricHaarSubgroupsStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqIntegralFactorQuotient
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_04.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodGroupsReduceSplitPlaceFamilySucc
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_QRed_inv_of_prod
import Theorems.hex_55.hex_c8.Thm_GlobalTheory_QRed_off_of_not
import Theorems.hex_3b.hex_e8.Thm_GlobalTheory_QRed_IsLocGrp_exists_equiv
import Theorems.hex_6d.hex_ee.Thm_GlobalTheory_QRed_IsLocSub_closed
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_QRed_IsLocSub_mul_mem_iff
import Theorems.hex_a5.hex_db.Thm_GlobalTheory_QRed_exists_haar_sub
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_4e.hex_7d.Thm_Formalism_L2_Th1_E_Power_closed
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1b.hex_1b.Thm_GlobalTheory_FinPl_KOpen_isClosed_grpAt
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_CovolTransport_exists_equiv
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_Mem_InfGroup_exists_equiv
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_WeilTieCompare_exists_equiv
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QRed
variable {D : D7}
variable {k Y : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Fintype Y] [DecidableEq Y]
variable {V : HSp D} {w : Pl D} {gl : GL Y k →* GA D V}
variable [MeasurableSpace k] [BorelSpace k]
variable {R : Subgroup (GA D V)} {R₀ : Subgroup (GL Y k)}
namespace GlobalTheory.QRed
theorem _root_.solution (h : IsLocGrp V w gl) (hR : IsLocSub w gl R R₀) {P P' : Pl D → Prop} (hP : ∀ v, P v ↔ w = v ∨ P' v)
    (hw : ¬ P' w) (ih : ∀ ρ : Measure (R.subgroupOf (grpAt V P')), ρ.IsHaarMeasure → ρ.IsInvInvariant)
    (ρ : Measure (R.subgroupOf (grpAt V P))) (hρ : ρ.IsHaarMeasure) : ρ.IsInvInvariant := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  haveI := (GlobalTheory.FinPl.KOpen.isClosed_grpAt V P').locallyCompactSpace
  haveI : BorelSpace (GL Y k) := GlobalTheory.SplitFlip.borel_GL
  have c1 : IsClosed ((R.subgroupOf (grpAt V P') : Subgroup _) : Set (grpAt V P')) := hR.1.preimage continuous_subtype_val
  haveI := c1.locallyCompactSpace
  haveI := (hR.closed h).locallyCompactSpace
  obtain ⟨e, he⟩ := h.exists_equiv hP hw
  have hm : ∀ a b, e (a, b) ∈ R.subgroupOf (grpAt V P) ↔ a ∈ R.subgroupOf (grpAt V P') ∧ b ∈ R₀ := fun a b => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, he]
    exact hR.mul_mem_iff h (off_of_not hw a.2) b
  obtain ⟨s, hs, hs1⟩ := exists_haar_sub (hR.closed h)
  haveI := hR.2.2.2 s hs hs1
  exact inv_of_prod (resEquiv e hm) ρ s ih
end GlobalTheory.QRed
