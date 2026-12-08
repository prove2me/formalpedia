-- Prove2me | solution 1 for GlobalTheory.Unf.HaarCoord.isMulRightInvariant_map_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:21:21.606638+00:00
-- url     : https://prove2.me/submissions/d9297496-057c-4a05-be5f-fb49d906a146

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructureStatement
import Definitions.hex_5e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsMulRightInvariantMapWittFlagCoordinatesHaar
import Theorems.hex_57.hex_05.Thm_GlobalTheory_Unf_HaarCoord_isMulRightInvariant_map
import Theorems.hex_ef.hex_3e.Thm_GlobalTheory_Unf_HaarCoord_coord_mul
import Theorems.hex_60.hex_c7.Thm_P2M_GlobalTheory_Unf_HaarCoord_measurableAdd__addSubgroup_3bd3fdc4def0
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_Unf_HaarCoord_measurePreserving_triple
import Theorems.hex_56.hex_e9.Thm_GlobalTheory_Unf_HaarCoord_continuous_UX_mul
import Theorems.hex_63.hex_21.Thm_GlobalTheory_Unf_HaarCoord_measurable_shift
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_46.hex_f7.Thm_GlobalTheory_UnitU_isUnitU_exists_unique_rightInvariant
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_UnitU_topology
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.HaarCoord
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
namespace GlobalTheory.Unf.HaarCoord
theorem _root_.solution : ∀ (D : D7) (V V₀ : HSp D) (ρ : ℕ) (d : HypDec V V₀ ρ) (vb : VolM D ρ V₀.rank) (vU : VolU D ρ) (e : skewA D ρ × (Mx D ρ V₀.rank × UX D ρ) ≃ᵐ flagN d), (∀ p, (e p : GA D V) = d.nC p.1 * (d.nB p.2.1 * d.levi p.2.2.1)) → ∀ (lC : Measure (skewA D ρ)), lC.IsAddHaarMeasure → SFinite lC → ((lC.prod (vb.μ.prod vU.ν)).map e).IsMulRightInvariant := by
  intro D V V₀ ρ d vb vU e he lC hC hS
  obtain ⟨a1, a2, a3, a4, -⟩ := lattice_Mx D ρ ρ
  obtain ⟨b1, b2, b3, b4, -⟩ := lattice_Mx D ρ V₀.rank
  obtain ⟨u1, u2, u3⟩ := GlobalTheory.UnitU.topology D ρ
  have : BorelSpace (Mx D ρ ρ) := ⟨rfl⟩
  have : BorelSpace (Mx D ρ V₀.rank) := ⟨rfl⟩
  have : BorelSpace (UX D ρ) := ⟨rfl⟩
  have := vb.covol.1
  have := vU.unit.1
  have : vU.ν.IsMulRightInvariant := (GlobalTheory.UnitU.isUnitU_exists_unique_rightInvariant D ρ).2.2 _ vU.unit
  have : SFinite vb.μ := inferInstance
  have : SFinite vU.ν := inferInstance
  have : MeasurableAdd₂ (Mx D ρ ρ) := inferInstance
  have : MeasurableAdd₂ (skewA D ρ) := measurableAdd₂_addSubgroup _
  have : MeasurableAdd₂ (Mx D ρ V₀.rank) := inferInstance
  have : MeasurableMul (UX D ρ) := inferInstance
  refine isMulRightInvariant_map _ e ?_
  rintro ⟨c', b', u'⟩
  refine ⟨_, measurePreserving_triple lC vb.μ vU.ν (measurable_shift V₀ ρ c' b') (continuous_UX_mul b').measurable u', ?_⟩
  rintro ⟨c, b, u⟩
  apply Subtype.ext
  rw [Subgroup.coe_mul, he, he, he]
  exact coord_mul d c c' b b' u.1 u'.1
end GlobalTheory.Unf.HaarCoord
