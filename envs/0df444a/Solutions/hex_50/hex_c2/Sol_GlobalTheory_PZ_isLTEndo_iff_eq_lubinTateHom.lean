-- Prove2me | solution 1 for GlobalTheory.PZ.isLTEndo_iff_eq_lubinTateHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:29:51.025637+00:00
-- url     : https://prove2.me/submissions/6b4dd6ec-b258-415c-99aa-a0abb07bf7b4

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUnique
import Theorems.hex_4f.hex_d8.Thm_GlobalTheory_PZ_isLubinTateSeries_ltSeries
import Theorems.hex_a2.hex_f2.Thm_GlobalTheory_PZ_subst_ltSeries
import Theorems.hex_62.hex_d7.Thm_GroundTheory_LocalField_FormalGroup_subst_lubinTateHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.PZ
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
namespace GlobalTheory.PZ
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l)
    [Finite (IsLocalRing.ResidueField ↥(OL K))] (π : ↥(OL K)) (hπ : Irreducible π),
    ∃ hf : IsLubinTateSeries π (ltSeries K π),
      ∀ (a : ↥(OL K)) (φ : PowerSeries ↥(OL K)),
        IsLTEndo K π a φ ↔ φ = (lubinTateHom hπ hf hf a).toPowerSeries := by
  intro l _ K _ π hπ
  refine ⟨isLubinTateSeries_ltSeries K π, fun a φ => ⟨?_, ?_⟩⟩
  · rintro ⟨h0, h1, h2⟩
    exact eq_lubinTateHom_toPowerSeries hπ _ _ a h0 h1 (by rw [subst_ltSeries K π h0, h2])
  · rintro rfl
    have h0 := (lubinTateHom hπ (isLubinTateSeries_ltSeries K π) (isLubinTateSeries_ltSeries K π) a).constantCoeff_eq_zero
    refine ⟨h0, coeff_one_lubinTateHom hπ _ _ a, ?_⟩
    rw [← subst_ltSeries K π h0]
    exact subst_lubinTateHom hπ _ _ a
end GlobalTheory.PZ
