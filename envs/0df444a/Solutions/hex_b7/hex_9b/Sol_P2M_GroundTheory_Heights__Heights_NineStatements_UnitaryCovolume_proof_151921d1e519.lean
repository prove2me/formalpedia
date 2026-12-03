-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolume_proof_151921d1e519
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:46:43.540121+00:00
-- url     : https://prove2.me/submissions/5e025295-4f78-4db1-a203-45d12d7cd74c

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Definitions.hex_de.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ExistsIsZBasisOfLe
import Theorems.hex_a7.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_exists_isZBasis_of_le_f4f196d58c71
import Theorems.hex_1a.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_covolZ_eq_of_family_b0383648b6ee
import Theorems.hex_e3.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_two_mul_card_cm_b8da9c6495b5
import Theorems.hex_c9.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Module
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryCovolume
theorem _root_.solution : UnitaryCovolume.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ Em _ _ _ D z hz I hIL hI _ ρ v hv
  have hex := exists_isZBasis_of_le hIL D.herm.fg
  have hnz : ∃ ρ' v', IsNzFamily I ρ' v' := ⟨ρ, v, hv⟩
  have hn := D.herm.finrank_eq_two_mul_card_cm
  have hpos : 0 < finrank ℚ Em := Module.finrank_pos
  have key : ∀ ρ' (v' : Fin ρ' → Fin D.N → Em), IsNzFamily I ρ' v' →
      D.covolZ z I = (∏ τ, (D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v').det.re) /
          ((Submodule.span (𝓞 Em) (Set.range v')).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) *
        rootDiscr Em ^ (D.f * ρ) := by
    intro ρ' v' hv'
    obtain ⟨m, b, hb⟩ := hex
    have h1 := card_zBasis_eq_mul_finrank hv hb
    have h2 := card_zBasis_eq_mul_finrank hv' hb
    have hρ : ρ' = ρ := Nat.eq_of_mul_eq_mul_right hpos (h2.symm.trans h1)
    subst hρ
    rw [D.covolZ_eq_of_family hz hI hv' ⟨m, b, hb⟩]
    congr 1
    rw [rootDiscr, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hn]
    congr 1
    have hf : D.f = Fintype.card Ψ := rfl
    have hc : (Fintype.card Ψ : ℝ) ≠ 0 := by
      have : 0 < Fintype.card Ψ := by omega
      positivity
    rw [hf]
    push_cast
    field_simp
  unfold FullerData.nz HermDatum.nz
  rw [dif_pos hnz]
  exact key _ _ hnz.choose_spec.choose_spec
end UnitaryCovolume
end GroundTheory.Heights₂.Heights.NineStatements
