-- Prove2me | solution 1 for GlobalTheory.SideLevel.surj_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:15:31.702948+00:00
-- url     : https://prove2.me/submissions/6cd13827-9349-4a0a-9635-885078ae8a7f

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatMatExists
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassPresOfFiniteIndexSubLevelStatement
import Definitions.hex_ed.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassPresFormsFiniteGroupHeckeOperatorsStatement
import Definitions.hex_10.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSublevelFiniteIndexMorePlacesStatement
import Definitions.hex_53.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocksStatement
import Definitions.hex_c0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeRepresentativesSplitPlaceSmallerLevelStatement
import Definitions.hex_de.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HermitianLatticeInvariantUnderLevelStatement
import Definitions.hex_cd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideRealMoreLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SideLevel
open Formalism.IndefR.Lev
theorem solution {A G : Type} [Group A] [Group G] {J Q Q' : Subgroup A} (h : Q' ≤ Q) (red : Q →* G)
    (hs : Function.Surjective red) (hk : ∀ q : Q, red q = 1 ↔ (q : A) ∈ J)
    (hm : ∀ g ∈ Q, ∃ g' ∈ Q', g⁻¹ * g' ∈ J) : Function.Surjective (red.comp (Subgroup.inclusion h)) := by
  intro g
  obtain ⟨q, rfl⟩ := hs g
  obtain ⟨g', hg', hJ⟩ := hm q q.2
  refine ⟨⟨g', hg'⟩, ?_⟩
  have h1 : red (q⁻¹ * ⟨g', h hg'⟩) = 1 := (hk _).2 hJ
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1.symm
