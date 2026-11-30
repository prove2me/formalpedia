-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.groups_sset_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:07.484787+00:00
-- url     : https://prove2.me/submissions/b064e4d9-c82a-4388-b3e3-9ec77a72ff66

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_20.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_Groups
import Theorems.hex_ac.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_groups_invL
import Theorems.hex_c7.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_groups_invR
import Theorems.hex_1d.hex_38.Thm_Formalism_FourierDecayAlt_P_B2x2_closedN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (hK : IsCompact (UWset k r z)) :
    IsClosed (Sset k r z) := by
  have hN : IsClosed (Nset k r) := (Formalism.FourierDecayAlt.P.B2x2.closedN k r).closed
  have : CompactSpace (UWset k r z) := isCompact_iff_compactSpace.mp hK
  have hc : Continuous fun p : UWset k r z × Mat k r =>
      Hpk k r * ((p.1 : Mat k r))ᴴ * Hpk k r * p.2 := by
    refine Continuous.matrix_mul ?_ continuous_snd
    refine Continuous.matrix_mul ?_ continuous_const
    refine Continuous.matrix_mul continuous_const ?_
    exact (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose
  have e : Sset k r z = Prod.snd '' {p : UWset k r z × Mat k r |
      Hpk k r * ((p.1 : Mat k r))ᴴ * Hpk k r * p.2 ∈ Nset k r} := by
    ext s
    constructor
    · rintro ⟨h, hh, m, hm, rfl⟩
      refine ⟨(⟨h, hh⟩, h * m), ?_, rfl⟩
      show Hpk k r * hᴴ * Hpk k r * (h * m) ∈ Nset k r
      rw [← Matrix.mul_assoc, groups_invL hh.1, Matrix.one_mul]
      exact hm
    · rintro ⟨⟨⟨h, hh⟩, s'⟩, hp, rfl⟩
      refine ⟨h, hh, _, hp, ?_⟩
      show s' = h * (Hpk k r * hᴴ * Hpk k r * s')
      rw [← Matrix.mul_assoc, groups_invR hh.1, Matrix.one_mul]
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ (hN.preimage hc)
end ReciprocityTheory.ChartRestriction.DS.Lap
